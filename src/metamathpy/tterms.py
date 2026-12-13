"""
Terms represented as trees
"""
from line_profiler import profile

try:
    profile
except NameError:
    profile = lambda x: x

def compose(s2, s1):
    """
    equivalent substitution to performing s1 followed by s2
    """
    s21 = {}
    for v1, t1 in s1.items():
        t1 = substitute(t1, s2)
        t = t1.prule.consequent.tokens
        if not (len(t) == 2 and t[1] == v1): s21[v1] = t1
    for v2, t2 in s2.items():
        if v2 not in s1: s21[v2] = t2
    return s21

class Term:
    def __init__(self, typecode, prule, children=()):
        # order of children should match order of prule's mandatory variables
        self.typecode = typecode
        self.prule = prule
        self.children = children
        # cache tokenization
        self._tokens = None

    def tokenize(self, clear=False):

        # clear cache if requested
        if clear: self._tokens = None

        # retokenize if cache is cleared
        if self._tokens is None:
            if self.prule is None:
                self._tokens = (self.typecode,)
            elif len(self.children) == 0:
                self._tokens = self.prule.consequent.tokens[1:]
            else:
                s = {v: "$n" if c is None else c.tokenize(clear) for (v,c) in zip(self.prule.mandatory.keys(), self.children)}
                self._tokens = self.prule.scheme.substitute(s)[1:]

        # return cached result
        return self._tokens

    def __repr__(self, prefix=''):
        # c = '\n'.join([c.__repr__(prefix+' ') for c in self.children])
        # return f'{prefix}Term({self.typecode}, {self.prule.consequent.label},\n{c})'
        return f"'{str(self)}'"

    def __str__(self, clear=False):
        return " ".join(self.tokenize(clear))

    def substitute(self, substitution):
        """
        direct substitution into term
        substitution = {var symbol: replacement term, ...}
        returns new term
        """
        t = self.prule.consequent.tokens
        if len(t) == 2 and t[1] in substitution: return substitution[t[1]]

        children = tuple(c.substitute(substitution) for c in self.children)
        return Term(self.typecode, self.prule, children)

    def contains(self, variable):
        """
        occurs check
        """
        t = self.prule.consequent.tokens
        if len(t) == 2 and t[1] == variable: return True

        for c in self.children:
            if c.contains(variable): return True

        return False

    def unify_with(self, other, variables):
        ts = self.prule.consequent.tokens
        to = other.prule.consequent.tokens
        if len(ts) == 2 and ts[1] in variables and not other.contains(ts[1]):
            return {ts[1]: other}
        elif len(to) == 2 and to[1] in variables and not self.contains(to[1]):
            return {to[1]: self}
        elif self.prule.consequent.label != other.prule.consequent.label:
            return None
        else:
            sub = {}
            for (cs, co) in zip(self.children, other.children):
                c_sub = cs.unify_with(co, variables)
                if c_sub is None: return None
                sub = compose(sub, c_sub)
            return sub

class EarleyQueue:
    def __init__(self):
        self.content = set()
        self.ordered = []

    @profile
    def push(self, rule, current, origin, subst):
        key = (rule.consequent.label, current, origin)
        if key in self.content: return
        self.content.add(key)
        self.ordered.append((rule, current, origin, subst))

    @profile
    def push_fresh(self, rules, origin):
        """
        Adds (r, 0, origin, {}) for each r in rules
        **assumes these are not already present in queue**
        """
        self.content.update([(r.consequent.label, 0, origin) for r in rules])
        self.ordered.extend([(r, 0, origin, {}) for r in rules])

    @profile
    def __iter__(self):
        # queue can grow during iteration
        yield from self.ordered

@profile
def parse_term(tokens, syntax_rules, typecode):
    """
    tokens: token sequence to parse
    syntax_rules[t]: list of syntax rules for type t
    typecode: top-level type for token sequence
    uses Earley-style parser
    returns None if parse fails, otherwise parsed term root node
    """

    # init Earley parse states
    # (rule, current, origin, subst) in S[k] means rule[:current] can produce tokens[origin:k] after applying subst
    # subst[variable token] = term node
    S = [EarleyQueue() for _ in range(len(tokens)+1)]
    S[0].push_fresh(syntax_rules[typecode], 0)

    for k, S_k in enumerate(S):

        # track which typecodes have already been added in the prediction operation
        tcs_predicted = set()
        if k == 0: tcs_predicted.add(typecode)
        # print(f"**** {k=} of {len(S)} ****")

        # process current parse states
        for (rule, current, origin, subst) in S_k.ordered:
            rtype = rule.consequent.tokens[0]
            rtoks = rule.consequent.tokens[1:]

            # check if current production rule is unfinished
            if current < len(rtoks):

                # prediction: start new rule states for current token if nonterminal (mandatory variable)
                if rtoks[current] in rule.mandatory:
                    tc = rule.mandatory[rtoks[current]] # typecode of nonterminal
                    if tc in tcs_predicted: continue # don't repush duplicates
                    tcs_predicted.add(tc)
                    S_k.push_fresh(syntax_rules[tc], k)

                # scanning: advance current rule state past current token if matching terminal (constant)
                elif k < len(tokens) and rtoks[current] == tokens[k]:
                    S[k+1].push(rule, current+1, origin, subst)

            else:
                # production finished, create term node for it
                t = Term(rtype, rule, tuple(subst[v] for v in rule.mandatory))

                # print("finished", rule.consequent.label, " ".join(rule.consequent.tokens), current, origin)

                # return term if full parse succeeded
                if (k, rtype, origin) == (len(tokens), typecode, 0): return t

                # completion: advance other rules whose variables can be expanded by current production
                for (r, c, j, s) in S[origin].ordered:
                    # skip other rules that are already completed
                    if c == len(r.consequent.tokens[1:]): continue

                    # only advance other rules currently at mandatory variables of the correct type
                    tok = r.consequent.tokens[1:][c] # current token in r
                    if tok in r.mandatory and r.mandatory[tok] == rtype:

                        # make sure no inconsistent substitutions
                        if tok in s: assert str(s[tok]) == str(t)

                        # bind other rule's mandatory variable to current rule's term
                        s_new = dict(s) # copy, not in-place
                        s_new[tok] = t
                        S_k.push(r, c+1, j, s_new)

    return None

@profile
def main():

    import src.metamathpy.setmm as ms
    db = ms.load_pl()
    rules = db.rules_up_to("mp2")

    tph = Term("wff", db.rules["wph"])
    tps = Term("wff", db.rules["wps"])
    ti = Term("wff", db.rules["wi"], (tph, tps))
    subst = {"ph": ti, "ps": tph}
    print(subst)
    ts = ti.substitute(subst)
    print(tph)
    print(tps)
    print(ti)
    print(ts)
    assert tph.contains("ph")
    assert not tps.contains("ph")
    assert ti.contains("ph") and ti.contains("ph")
    assert ts.contains("ph") and ts.contains("ph")

    sub = ti.unify_with(ti, ("ph","ps"))
    print(sub)
    sub = ti.unify_with(ts, ("ph","ps"))
    print(sub)

    # # print(rules["wff"]["wph"])
    # print(db.rules["wi"])
    # print(db.rules["wi"].mandatory)

    print("parse tests:")
    tests = [
        ("ph", True, "wff"),
        ("ps", True, "wff"),
        ("( ph -> ps )", True, "wff"),
        ("-. ph", True, "wff"),
        ("-. ps", True, "wff"),
        ("( ph -> ( ph -> ps ) )", True, "wff"),

        ("ph -> ps", False, "wff"),
        ("-.", False, "wff"),
        ("( ph ->", False, "wff"),

        ("A. x ph", True, "wff"),
        ("A. x x = x", True, "wff"),
        ("A. x -. x = x", True, "wff"),
        ("A. x E. y x = y", True, "wff"),

        ("A. x", False, "wff"),
        ("A. x x =", False, "wff"),
        ("A. x -. x", False, "wff"),
        ("A. x E. y x y", False, "wff"),

        ("( ph -> ( A. x x = x -> ps ) )", True, "wff"),
        ("{ x | ph }", False, "wff"),
        ("{ x | ph }", True, "class"),
        ("A. x { x | ph } = { x | ph }", True, "wff"),

        # ("( G GrpOpHom H )", True, "class"), # only parses if OLD axiom in a mathbox loaded

    ]

    # db = ms.load_all()
    db = ms.load_to("2p2e4")
    rules = db.rules_up_to("mathbox") # just focus on main set.mm
    syntax_rules = {k: v for (k, v) in rules.items() if k not in ("|-", "all")}
    for (s, t, tc) in tests:
        result = parse_term(s.split(), syntax_rules, tc)
        print(s, t, tc, result)
        assert t == (result != None)
        if result != None:
            assert s == str(result)
    print("all passed")

    print("big test...")
    syntax_rules = {k: v for (k, v) in rules.items() if k not in ("|-", "all")}
    print("loaded.")
    for r,rule in enumerate(rules["all"]):
    # for r,rule in enumerate(rules["all"][37734:37735]):
        # if r == 100: break
        print(f"{r} of {len(rules['all'])}")
        for statement in rule.essentials + (rule.consequent,):
            if statement.tokens[0] != "|-": continue
            term = parse_term(statement.tokens[1:], syntax_rules, "wff")
            print("parsed stmt:", statement.label, " ".join(statement.tokens))
            if term is None:
                print("rule:", rule)
            assert term is not None
            assert str(term) == " ".join(statement.tokens[1:])

if __name__ == "__main__": main()

