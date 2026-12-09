"""
Tree Term Indexing
Index is a prefix tree (trie) of the level-order traversals of the term trees
"""
from collections import deque
import src.metamathpy.tterms as tt

class TrieIndexNode:
    """
    One node in the trie index
    Corresponds to a leading sequence of syntax rule expansions in a term tree's level-order traversal
    Has branches for each possible syntax rule at the next level-order expansion position
    Has a data list field for storing associated information for later retrieval
    """
    def __init__(self, data=None):
        if data is None: data = []
        self.data = data
        self.branches = {} # branches[syntax rule label] = child trie index node

    def tree_string(self, prefix="", label=""):
        """
        Recursive helper for printing subtrie at this node
        prefix: leading whitespace
        label: syntax rule label on edge leading to this node
        """
        s = [f"{prefix}{label}: {self.data}"]
        for (label, child_node) in self.branches.items():
            s.append(child_node.tree_string(prefix+' ', label))
        return f"\n".join(s)

    def instantiate_tail(self, queue, variable_rule_labels, subst):
        """
        Recursive helper for instantiation
        queue is remaining level-order queue of term tree nodes in term being instantiated
        variable_rule_labels, subst as in TrieIndex.instantiate
        subst is grown during recursion
        """

        # if queue is empty, term has been processed
        # if len(queue) == len(self.branches) == 0: # should branches be empty too?
        if len(queue) == 0:
            yield self.data, subst
            return

        # term not done yet, get next term node
        term_node = queue.popleft()
        term_label = term_node.prule.consequent.label

        # try branches including variables
        for index_label, index_child in self.branches.items():

            # handle variable bindings
            if index_label in variable_rule_labels:

                # skip conflicts with existing bindings
                if index_label in subst and subst[index_label].tokenize() != term_node.tokenize():
                    continue

                # update bindings
                new_subst = dict(subst)
                new_subst[index_label] = term_node

                # recurse on tail without pushing term node's children
                new_queue = queue.copy()
                yield from index_child.instantiate_tail(new_queue, variable_rule_labels, new_subst)

            # handle constants
            elif index_label == term_label:

                # push term node's children and recurse on tail
                new_queue = queue.copy()
                for term_child in term_node.children: new_queue.append(term_child)
                yield from index_child.instantiate_tail(new_queue, variable_rule_labels, subst)

        return

class TrieIndex:
    def __init__(self):
        self.root = TrieIndexNode()
        self.node_count = 1

    def tree_string(self):
        return self.root.tree_string()

    def incorporate(self, term, data):
        """
        Incorporates term into index, storing data at its final leaf node
        """

        # start at root and advance through index trie nodes
        index_node = self.root

        # process fifo queue for level-order traversal of term tree nodes
        queue = deque([term])
        while len(queue) > 0:

            # get next term node
            term_node = queue.popleft()

            # update trie if prefix not already present
            label = term_node.prule.consequent.label
            if label not in index_node.branches:
                index_node.branches[label] = TrieIndexNode()
                self.node_count += 1

            # advance index node
            index_node = index_node.branches[label]

            # queue up term node children
            for child in term_node.children:
                queue.append(child)

        # store data
        index_node.data.append(data)

    def retrieve(self, term):
        """
        Retrieves data for provided term, or None if not incorporated
        """

        # start at root and advance through index trie nodes
        index_node = self.root

        # process fifo queue for level-order traversal of term tree nodes
        queue = deque([term])
        while len(queue) > 0:

            # get next term node
            term_node = queue.popleft()

            # return None if required branch not present
            label = term_node.prule.consequent.label
            if label not in index_node.branches: return None

            # advance index node
            index_node = index_node.branches[label]

            # queue up term node children
            for child in term_node.children:
                queue.append(child)

        # return stored data
        return index_node.data

    def instantiate(self, term, variable_rule_labels):
        """
        Retrieves incorporated terms that instantiate to this one
        variable_rule_labels is collection of branch labels for substitutable variables
        yields (data, subst) pairs where
            data is the data stored for a previously stored term
            subst[label] is the sub-term that should be substituted for the variable label to instantiate
        """

        # init fifo queue for level-order traversal of term tree nodes
        queue = deque([term])

        # recurse from root and advance through index trie nodes
        yield from self.root.instantiate_tail(queue, variable_rule_labels, {})

if __name__ == "__main__":

    import src.metamathpy.setmm as ms
    db = ms.load_pl()
    # rules = db.rules_up_to(None)
    rules = db.rules_up_to("mp2")
    syntax_rules = {k: v for (k, v) in rules.items() if k not in ("|-", "all")}

    trie_index = TrieIndex()

    for rule in rules["|-"]:
        if len(rule.essentials) != 0: continue

        tokens = rule.consequent.tokens[1:]
        term = tt.parse_term(tokens, syntax_rules, "wff")
        print(f"incorporating {rule.consequent.label}: {' '.join(tokens)}")

        trie_index.incorporate(term, rule.consequent.label)
        print("new index:")
        print(trie_index.tree_string())

    for rule in rules["|-"]:
        if len(rule.essentials) != 0: continue

        tokens = rule.consequent.tokens[1:]
        term = tt.parse_term(tokens, syntax_rules, "wff")
        print(f"retrieving {rule.consequent.label}: {' '.join(tokens)}")
        data = trie_index.retrieve(term)
        assert rule.consequent.label in data

    for rule in rules["|-"]:
        if len(rule.essentials) != 0: continue

        tokens = rule.consequent.tokens[1:]
        term = tt.parse_term(tokens, syntax_rules, "wff")
        print(f"instantiating {rule.consequent.label}: {' '.join(tokens)}")
        for (data, subst) in trie_index.instantiate(term, {"wph","wps"}):
            print(data, subst)
            assert rule.consequent.label in data

    term = tt.parse_term("( ph -> ( ( ps -> ps ) -> ph ) )".split(), syntax_rules, "wff")
    print(f"instantiating {' '.join(term.tokenize())}")
    for (data, subst) in trie_index.instantiate(term, {"wph","wps"}):
        print(data, subst)
        assert "ax-1" in data

    # bigger test
    r_max = 2500
    db = ms.load_to("2p2e4")
    rules = db.rules_up_to("mathbox") # just focus on main set.mm
    syntax_rules = {k: v for (k, v) in rules.items() if k not in ("|-", "all")}
    trie_index = TrieIndex()
    for r, rule in enumerate(rules["|-"]):
        if len(rule.essentials) != 0: continue
        if r > r_max: break

        tokens = rule.consequent.tokens[1:]
        term = tt.parse_term(tokens, syntax_rules, "wff")
        trie_index.incorporate(term, rule.consequent.label)
        print(f"{trie_index.node_count} nodes after incorporating {r}: {rule.consequent.label}: {' '.join(tokens)}...")

    for r, rule in enumerate(rules["|-"]):
        if len(rule.essentials) != 0: continue
        if r > r_max: break

        tokens = rule.consequent.tokens[1:]
        term = tt.parse_term(tokens, syntax_rules, "wff")
        print(f"retrieving {r}: {rule.consequent.label}: {' '.join(tokens)}")
        data = trie_index.retrieve(term)
        assert rule.consequent.label in data

        print(f"instantiating {r}: {rule.consequent.label}: {' '.join(tokens)}")
        variable_labels = {f.label for f in rule.floatings}
        print(variable_labels)
        all_data = []
        for (data, subst) in trie_index.instantiate(term, variable_labels):
            all_data.extend(data)
        assert rule.consequent.label in all_data
