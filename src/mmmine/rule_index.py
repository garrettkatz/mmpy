import src.metamathpy.tterms as tt

class IndexNode:
    def __init__(self):
        self.branches = {} # branches[statement position][prule label] = child index node

    def incorporate_term(self, term, position, index_nodes):
        if position not in self.branches: self.branches[position] = {}

    def incorporate(self, rule_terms, index_nodes):
        pass

if __name__ == "__main__":

    import src.metamathpy.setmm as ms
    db = ms.load_pl()
    # rules = db.rules_up_to(None)
    rules = db.rules_up_to("mp2")
    print(len(rules["all"]))

    syntax_rules = {k: v for (k, v) in rules.items() if k not in ("|-", "all")}

    H = 0

    index_root = IndexNode()
    index_nodes = {" $ ".join([""]*(H+1)): index_root}
    for rule in rules["|-"]:
        if len(rule.essentials) != H: continue

        tokens = [rule.consequent.tokens[1:]]
        tokens.extend([e.tokens[1:] for e in rule.essentials])
        terms = [tt.parse_term(toks, syntax_rules, "wff") for toks in tokens]

    print(index_nodes)
