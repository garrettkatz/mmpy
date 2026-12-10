"""
Rule index that is a prefix tree in the parallel level-order traversals of each essential and consequent term
In other words, each branch is a tuple of syntax rule labels, one per essential/consequent term that is not fully expanded
"""
from collections import deque
import src.metamathpy.tterms as tt

class RuleIndexNode:
    """
    One node in the rule index
    Corresponds to a leading sequence of per-term syntax rule expansions in the rule's terms' level-order traversals
    Has branches for each possible syntax rule tuple at the respective next level-order expansion positions
    Has a data list field for storing associated information for later retrieval
    """
    def __init__(self, data=None):
        if data is None: data = []
        self.data = data
        self.branches = {} # branches[syntax rule label tuple] = child index node

    def tree_string(self, prefix="", labels=()):
        """
        Recursive helper for printing subtrie at this node
        prefix: leading whitespace
        labels: syntax rule labels on edge leading to this node
        """
        s = [f"{prefix}{' '.join(labels)}: {self.data}"]
        for (labels, child_node) in self.branches.items():
            s.append(child_node.tree_string(prefix+' ', labels))
        return f"\n".join(s)

class RuleIndex:
    def __init__(self, syntax_rules, num_essentials):
        self.syntax_rules = syntax_rules
        self.num_essentials = num_essentials
        self.root = RuleIndexNode()
        self.node_count = 1

    def tree_string(self):
        return self.root.tree_string()

    def incorporate(self, rule, data):
        """
        Incorporates rule into index, storing data at its final leaf node
        """

        # parse terms for each statement in rule
        terms = [
            tt.parse_term(statement.tokens[1:], self.syntax_rules, "wff")
            for statement in rule.essentials + (rule.consequent,)]

        # start at root and advance through index trie nodes
        index_node = self.root

        # process fifo queues for level-order traversals of term tree nodes
        queues = [deque([t]) for t in terms]
        while any([len(q) > 0 for q in queues]):

            # get next per-term tree nodes
            term_nodes = [q.popleft() if len(q) > 0 else None for q in queues]

            # get branch labels
            labels = tuple("." if n is None else n.prule.consequent.label for n in term_nodes)

            # update trie if prefix not already present
            if labels not in index_node.branches:
                index_node.branches[labels] = RuleIndexNode()
                self.node_count += 1

            # advance index node
            index_node = index_node.branches[labels]

            # queue up term node children
            for (q, n) in zip(queues, term_nodes):
                if n is not None:
                    q.extend(n.children)

        # store data
        index_node.data.append(data)

    def retrieve(self, rule):
        """
        Retrieves data for provided rule, or None if not incorporated
        """

        # parse terms for each statement in rule
        terms = [
            tt.parse_term(statement.tokens[1:], self.syntax_rules, "wff")
            for statement in rule.essentials + (rule.consequent,)]

        # start at root and advance through index trie nodes
        index_node = self.root

        # process fifo queues for level-order traversals of term tree nodes
        queues = [deque([t]) for t in terms]
        while any([len(q) > 0 for q in queues]):

            # get next per-term tree nodes
            term_nodes = [q.popleft() if len(q) > 0 else None for q in queues]

            # get branch labels
            labels = tuple("." if n is None else n.prule.consequent.label for n in term_nodes)

            # return None if required branch not present
            if labels not in index_node.branches: return None

            # advance index node
            index_node = index_node.branches[labels]

            # queue up term node children
            for (q, n) in zip(queues, term_nodes):
                if n is not None:
                    q.extend(n.children)

        # return stored data
        return index_node.data

    def matches(self, dependency_pool, conclusion):
        """
        Find incorporated rules that can match inputs
        dependency_pool is list of terms available to be matched with essentials
        conclusion is term to be matched with consequent
        returns list of (matched leaf node, dep_idx)
        dep_idx[e] is list of indices in dependency_pool whose terms match essential hypothesis e
        """

        # set up frontier of index nodes and dependency indices
        frontier = [(self.root, [list(range(len(dependency_pool)))]*self.num_essentials)]

        # process fifo queues for level-order traversals of term tree nodes
        queues = [deque([t]) for t in dependency_pool + [conclusion]]
        while any([len(q) > 0 for q in queues]):

            # get next per-term tree nodes and their labels
            term_nodes = [q.popleft() if len(q) > 0 else None for q in queues]
            pool_labels = tuple("." if n is None else n.prule.consequent.label for n in term_nodes)

            # populate new index node frontier
            new_frontier = []
            for (index_node, dependency_indices) in frontier:
                for branch_labels, child_node in index_node.branches.items():

                    # prune if conclusion doesn't match
                    if branch_labels[-1] != pool_labels[-1]: continue

                    # check dependency matches
                    child_indices = []
                    for (branch_label, dep_idx) in zip(branch_labels[:-1], dependency_indices):
                        child_idx = [i for i in dep_idx if branch_label == pool_labels[i]]
                        # prune if no matching dependencies left in pool
                        if len(child_idx) == 0: break
                        child_indices.append(child_idx)

                    # short list means prune
                    if len(child_indices) < self.num_essentials: continue

                    # if here, did not prune, add to frontier
                    new_frontier.append((child_node, child_indices))

            # advance to new frontier
            frontier = new_frontier

            # stop early if frontier is empty
            if len(frontier) == 0: break

            # queue up term node children
            for (q, n) in zip(queues, term_nodes):
                if n is not None:
                    q.extend(n.children)

        # return matches in frontier
        return frontier

if __name__ == "__main__":

    import src.metamathpy.setmm as ms
    db = ms.load_pl()
    # rules = db.rules_up_to(None)
    rules = db.rules_up_to("mp2")
    print(len(rules["all"]))

    syntax_rules = {k: v for (k, v) in rules.items() if k not in ("|-", "all")}

    rule_indexes = {} # num essentials -> RuleIndex

    for rule in rules["|-"]:
        E = len(rule.essentials)
        if E not in rule_indexes:
            rule_indexes[E] = RuleIndex(syntax_rules, E)

        print(f"incorporating {rule.consequent.label} ({E=}): {' '.join(rule.consequent.tokens)}")
        rule_indexes[E].incorporate(rule, rule.consequent.label)
        print("new index:")
        print(rule_indexes[E].tree_string())

    for rule in rules["|-"]:
        E = len(rule.essentials)

        print(f"retrieving {rule.consequent.label} ({E=}): {' '.join(rule.consequent.tokens)}")
        data = rule_indexes[E].retrieve(rule)
        assert rule.consequent.label in data

    for rule in rules["|-"]:
        E = len(rule.essentials)

        # parse terms for each statement in rule
        terms = [
            tt.parse_term(statement.tokens[1:], syntax_rules, "wff")
            for statement in rule.essentials + (rule.consequent,)]

        print(f"self-matching {rule.consequent.label} ({E=}): {' '.join(rule.consequent.tokens)}")
        all_data = []
        for (node, dep_idx) in rule_indexes[E].matches(terms[:-1], terms[-1]):
            if all([i in di for (i, di) in enumerate(dep_idx)]):
                all_data.extend(node.data)
        assert rule.consequent.label in all_data

    # bigger test
    r_max = 2500
    db = ms.load_to("2p2e4")
    rules = db.rules_up_to("mathbox") # just focus on main set.mm
    syntax_rules = {k: v for (k, v) in rules.items() if k not in ("|-", "all")}
    rule_indexes = {}
    for r, rule in enumerate(rules["|-"]):
        if r > r_max: break

        E = len(rule.essentials)
        if E not in rule_indexes:
            rule_indexes[E] = RuleIndex(syntax_rules, E)

        rule_indexes[E].incorporate(rule, rule.consequent.label)
        print(f"{rule_indexes[E].node_count} nodes after incorporating {r}: {rule.consequent.label} ({E=}): {' '.join(rule.consequent.tokens)}...")

    for r, rule in enumerate(rules["|-"]):
        if r > r_max: break
        E = len(rule.essentials)

        print(f"retrieving {r}: {rule.consequent.label} ({E=}): {' '.join(rule.consequent.tokens)}")
        data = rule_indexes[E].retrieve(rule)
        assert rule.consequent.label in data

        print(f"self-matching...")
        terms = [
            tt.parse_term(statement.tokens[1:], syntax_rules, "wff")
            for statement in rule.essentials + (rule.consequent,)]
        all_data = []
        for (node, dep_idx) in rule_indexes[E].matches(terms[:-1], terms[-1]):
            if all([i in di for (i, di) in enumerate(dep_idx)]):
                all_data.extend(node.data)
        assert rule.consequent.label in all_data

