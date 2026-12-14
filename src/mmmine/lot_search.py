from collections import deque
import src.metamathpy.tterms as tt

class TermLot:
    """
    Rewindable level-order traversal of a term tree
    """
    def __init__(self, term):
        self.term = term
        self.queue = deque([term])
        self.history = []

    def done(self):
        return len(self.queue) == 0

    def node(self):
        return None if len(self.queue) == 0 else self.queue[0]

    def advance(self):
        if len(self.queue) > 0:
            term_node = self.queue.popleft()
            self.queue.extend(term_node.children)
            self.history.append(term_node)
        else:
            self.history.append(None)

    def retreat(self):
        term_node = self.history.pop() if len(self.history) > 0 else None
        if term_node is not None:
            for _ in range(len(term_node.children)): self.queue.pop()
            self.queue.appendleft(term_node)


class LotrieNode:
    """
    One node in the rule trie
    Corresponds to a leading sequence of per-term syntax rule expansions in the rules' terms' level-order traversals
    Has branches for each possible syntax rule tuple at the respective next level-order expansion positions
    Has a data list field for storing associated information for later retrieval
    """
    def __init__(self, data=None):
        if data is None: data = []
        self.data = data
        self.branches = {} # branches[syntax rule label tuple] = child index node

    def trie_string(self, prefix="", labels=()):
        """
        Recursive helper for printing subtrie at this node
        prefix: leading whitespace
        labels: syntax rule labels on edge leading to this node
        """
        s = [f"{prefix}{' '.join(labels)}: {self.data}"]
        for (labels, child_node) in self.branches.items():
            s.append(child_node.trie_string(prefix+' ', labels))
        return f"\n".join(s)

class Lotrie:
    def __init__(self, syntax_rules):
        self.syntax_rules = syntax_rules
        self.root = LotrieNode()
        self.node_count = 1

    def tree_string(self):
        return self.root.trie_string()

    def incorporate(self, rule, data):
        """
        Incorporates rule into index, storing data at its final leaf node
        """

        # parse terms for each statement in rule
        terms = [
            tt.parse_term(statement.tokens[1:], self.syntax_rules, "wff")
            for statement in rule.essentials + (rule.consequent,)]

        # start at root and advance through trie
        trie_node = self.root

        # process fifo queues for level-order traversals of term nodes
        queues = [deque([t]) for t in terms]
        while any([len(q) > 0 for q in queues]):

            # get next per-term tree nodes
            term_nodes = [q.popleft() if len(q) > 0 else None for q in queues]

            # get branch labels ($ means traversal is complete for that term)
            labels = tuple("$" if n is None else n.prule.consequent.label for n in term_nodes)

            # update trie if prefix not already present
            if labels not in trie_node.branches:
                trie_node.branches[labels] = LotrieNode()
                self.node_count += 1

            # advance index node
            trie_node = trie_node.branches[labels]

            # queue up term node children
            for (q, n) in zip(queues, term_nodes):
                if n is not None:
                    q.extend(n.children)

        # store data
        trie_node.data.append(data)

def lot_sweep(db, term_nodes, trie_nodes, step, pools=None):

    # base case: sweep reached last step
    if step == len(term_nodes):
        yield (trie_nodes, pools)
        return

    # initialize pools if needed
    if pools is None: pools = [None]*len(term_nodes)

    # try each branch at current step
    for (branch_labels, child) in trie_nodes[step].branches.items():

        # initialize pools if needed
        if pools[step] is None:
            branch_pools = [list(range(step)) for _ in branch_labels]
            branch_pools[-1] = [step] # conclusion should match current step
        else:
            branch_pools = pools[step]

        # see if each label can be satisfied
        new_step_pools = []
        for (branch_label, pool) in zip(branch_labels, branch_pools):
            # carry forward pool for completed rule terms
            if branch_label == "$":
                new_pool = pool
            # filter pool by branch label before completion
            else:
                new_pool = [i for i in pool if (term_nodes[i].prule is None or term_nodes[i].prule.consequent.label == branch_label)]
            # stop early if any pool depleted
            if len(new_pool) == 0: break
            new_step_pools.append(new_pool)

        # prune search branch if any pools depleted
        if len(new_step_pools) < len(branch_labels): continue

        # before last step, expand current term node
        if step + 1 < len(term_nodes):
            prule = term_nodes[step].prule = db.rules[branch_labels[-1]]
            term_nodes[step].children = tuple(tt.Term(tc, None) for tc in prule.mandatory.values())

        # advance current trie_node
        new_trie_nodes = list(trie_nodes)
        new_trie_nodes[step] = child

        # advance pools
        new_pools = list(pools)
        new_pools[step] = new_step_pools

        # recurse on next step
        yield from lot_sweep(db, term_nodes, new_trie_nodes, step+1, new_pools)

        # undo expansions
        if step + 1 < len(term_nodes):
            term_nodes[step].prule = None
            term_nodes[step].children = ()

def lot_search(db, lotrie, goal, intermediate_steps):
    """
    entrypoint for lot search, initialization before recursion
    """

    # setup proof step term lots
    proof_terms = [
        tt.parse_term(statement.tokens[1:], lotrie.syntax_rules, "wff")
        for statement in goal.essentials + (goal.consequent,)]
    # including intermediates
    for _ in range(intermediate_steps):
        proof_terms.insert(-1, tt.Term("wff", None))

    print("init proof:")
    for t,term in enumerate(proof_terms): print(t, term)

    # init lot queues with term roots
    lots = [TermLot(t) for t in proof_terms]

    # init trie roots, pools, substitutions
    trie_nodes = [LotrieNode([e.label]) for e in goal.essentials] + [lotrie.root]*(intermediate_steps+1)
    pools = [None]*len(proof_terms)
    substs = [{} for _ in proof_terms]

    # launch recursion
    step = len(goal.essentials)
    result = lot_search_recurser(db, lots, trie_nodes, goal, step, pools, substs)

    if result is None: return None
    trie_nodes, pools = result

    return (proof_terms, trie_nodes, pools)

def lot_search_recurser(db, lots, trie_nodes, goal, step, pools, substs):
    """
    Recursively traverses and expands one step at a time until proof is found
    Returns pools for successful proof if any, else None
    """

    if step == len(lots):
        # stop when all steps have been justified
        if all([len(n.data) > 0 for n in trie_nodes]): return trie_nodes, pools
        # otherwise go back to beginning for next lot sweep, advancing lots
        step = len(goal.essentials)
        for q in lots: q.advance()

    # if current step is already justified, try proceeding
    if len(trie_nodes[step].data) > 0:
        result = lot_search_recurser(db, lots, trie_nodes, goal, step+1, pools, substs)
        # stop if successful
        if result is not None: return result

    # current step not justified yet, try each branch at current step
    for (branch_labels, child) in trie_nodes[step].branches.items():

        # initialize pools if needed
        if pools[step] is None:
            branch_pools = [list(range(step)) for _ in branch_labels]
            branch_pools[-1] = [step] # conclusion should match current step
        else:
            branch_pools = pools[step]

        # see if each label can be satisfied
        new_step_pools = []
        assert len(branch_labels) == len(branch_pools)
        for (branch_label, pool) in zip(branch_labels, branch_pools):
            # for completed term traversals, carry forward pool
            if branch_label == "$":
                new_pool = pool
            # for incomplete traversals, filter pool by branch label
            else:
                new_pool = []
                for i in pool:
                    # completed dependency can't match
                    if lots[i].done():
                        continue
                    inode = lots[i].node()
                    # unexpanded node matches anything
                    if inode.prule is None:
                        new_pool.append(i)
                        continue
                    # check for rule variable
                    if db.rules[branch_label].consequent.tag == "$f$":
                        # first occurrence matches anything
                        if branch_label not in substs[step]:
                            new_pool.append(i)
                            continue
                        # subsequent occurrence must have matching root
                        subroot = substs[step][branch_label]
                        if inode.prule.consequent.label == subroot.prule.consequent.label:
                            new_pool.append(i)
                            continue
                    # otherwise prule must match exact branch label
                    if inode.prule.consequent.label == branch_label:
                        new_pool.append(i)

            # stop early if any pool depleted
            if len(new_pool) == 0: break
            new_step_pools.append(new_pool)

        # prune search branch if any pools depleted
        if len(new_step_pools) < len(branch_labels): continue

        # before last step, expand current term node if not matching a rule variable
        conc_label = branch_labels[-1]
        if step + 1 < len(lots) and conc_label != "$" and db.rules[conc_label].consequent.tag != "$f$":
            term_node = lots[step].node()
            prule = term_node.prule = db.rules[branch_labels[-1]]
            term_node.children = tuple(tt.Term(tc, None) for tc in prule.mandatory.values())

        # advance current trie_node
        new_trie_nodes = list(trie_nodes)
        new_trie_nodes[step] = child

        # advance pools
        new_pools = list(pools)
        new_pools[step] = new_step_pools

        # recurse on next step
        new_substs = substs
        result = lot_search_recurser(db, lots, new_trie_nodes, goal, step+1, new_pools, new_substs)

        # stop if successful
        if result is not None: return result

        # undo expansions
        if step + 1 < len(lots) and branch_labels[-1] != "$" and db.rules[conc_label].consequent.tag != "$f$":
            lots[step].node().prule = None
            lots[step].node().children = ()

    # if current sweep failed, revert queues
    if step == len(goal.essentials):
        for q in lots: q.retreat()

    return None

if __name__ == "__main__":

    intermediate_steps = 0
    goal_label = "mpg"
    # goal_label = "mp2"

    import src.metamathpy.setmm as ms
    db = ms.load_to(goal_label)
    goal = db.rules[goal_label]
    rules = db.rules_up_to(goal_label)
    syntax_rules = {k: v for (k, v) in rules.items() if k not in ("|-", "all")}

    goal = db.rules["ax-mp"]

    # build lotrie
    print("building lotrie...")
    lotrie = Lotrie(syntax_rules)
    for rule in rules["|-"]:
        # print(f"incorporating {rule.consequent.label}: {' '.join(rule.consequent.tokens)}")
        lotrie.incorporate(rule, rule.consequent.label)
        # print("new index:")
        # print(lotrie.tree_string())
        # input('..')
    print(f"{lotrie.node_count} trie nodes")

    # run lot search
    result = lot_search(db, lotrie, goal, intermediate_steps)

    if result is None:
        print("no proof found...")
    else:
        print("found proof:")
        (proof_terms, trie_nodes, pools) = result
        for t, n, p in zip(proof_terms, trie_nodes, pools):
            print(t.__str__(clear=True), n.data, p)

    # # start at trie roots for each step (essentials ignored)
    # trie_nodes = [lotrie.root]*len(proof_terms)

    # # start at roots of proof terms
    # term_nodes = proof_terms

    # # first sweep over proof
    # print("*** first sweep ***")
    # step = len(goal.essentials)
    # sweep_count = 0
    # for i, (trie_nodes, pools) in enumerate(lot_sweep(db, term_nodes, trie_nodes, step)):
    #     sweep_count += 1
    #     # print(f"\nresult {i}:")
    #     # print(len(proof_terms), len(trie_nodes), len(pools))
    #     # for t, n, p in zip(proof_terms, trie_nodes, pools): print(t.__str__(clear=True), n.data, p)
    #     # input('..')
    # print(f"yields {sweep_count} results")


