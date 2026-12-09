from collections import deque
import src.metamathpy.tterms as tt

def level_order_traversal(term):
    queue = deque([(term, ())])
    while len(queue) > 0:
        term_node, path = queue.popleft()
        yield (term_node, path)
        for c, child in enumerate(term_node.children):
            queue.append((child, path + (c,)))

def path_retrieval(term, path):
    for c in path: term = term.children[c]
    return term

class IndexNode:
    def __init__(self, path=None, data=None):
        """
        This node collects possible prules for a term node at given path
        It is a Prefix Tree node in the level-order traversals of terms
        """
        self.path = path
        self.data = data
        self.branches = {} # branches[prule label] = child index node

    def __str__(self, prefix="", label=""):
        s = [f"{prefix}{label}: {self.path} {self.data}"]
        for (label, child_node) in self.branches.items():
            s.append(child_node.__str__(prefix+' ', label))
        return f"\n".join(s)

    def incorporate_term(self, term, index_nodes):
        index_node = self
        for (term_node, path) in level_order_traversal(term):

            if index_node.path is None:
                index_node.path = path
            else:
                assert index_node.path == path

            label = term_node.prule.consequent.label
            if label not in index_node.branches:
                index_node.branches[label] = IndexNode()

            index_node = index_node.branches[label]

        index_node.data = term

    def query(self, term):
        index_node = self

        while len(index_node.branches) > 0:
            print("query", list(index_node.branches.keys()))
            if index_node.data is not None: return index_node.data
            term_node = path_retrieval(term, index_node.path)
            label = term_node.prule.consequent.label
            if label not in index_node.branches:
                print(f"{label} not found")
                return None
            index_node = index_node.branches[label]

        if index_node.data is not None: return index_node.data
        print("ran out of branches")
        return None


if __name__ == "__main__":

    import src.metamathpy.setmm as ms
    db = ms.load_pl()
    # rules = db.rules_up_to(None)
    rules = db.rules_up_to("mp2")
    print(len(rules["all"]))

    syntax_rules = {k: v for (k, v) in rules.items() if k not in ("|-", "all")}

    H = 0

    index_root = IndexNode()
    # index_nodes = {" $ ".join([""]*(H+1)): index_root}
    index_nodes = {"": index_root}
    for rule in rules["|-"]:
        if len(rule.essentials) != H: continue
        print(rule)

        # # multi H
        # tokens = [rule.consequent.tokens[1:]]
        # tokens.extend([e.tokens[1:] for e in rule.essentials])
        # terms = [tt.parse_term(toks, syntax_rules, "wff") for toks in tokens]

        toks = rule.consequent.tokens[1:]
        term = tt.parse_term(toks, syntax_rules, "wff")

        index_root.incorporate_term(term, index_nodes)
        print("new index root:")
        print(index_root)

        # input('..')

    # print(index_nodes)

    for rule in rules["|-"]:
        if len(rule.essentials) != H: continue
        print(rule)
        toks = rule.consequent.tokens[1:]
        term = tt.parse_term(toks, syntax_rules, "wff")
        print("query:")
        result = index_root.query(term)
        print(result)

        input('..')
