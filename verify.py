#!/usr/bin/env python3
"""Checks the finite claims of the paper straight from the definitions.

Run:  python3 verify.py          (Python 3, no extra packages, well under one minute)

Words used here
  A pair is two graphs G and H on the same vertices. Parallel edges are allowed, loops are not.
  Every edge has two ends, one at each of its vertices.
  A matching collection M pairs up, at every vertex, all ends that meet there. Walking along the edges and
  jumping from an end to its partner splits all edges into closed walks. These are the cycles of M.
  M is simple if at every vertex every G-end is paired with an H-end and no cycle visits a vertex twice.
  The value of a pair in dimension n is E[p_G p_H], where the vertices carry independent random unit vectors in
  n-dimensional space and p_G is the polynomial of Jones and Potechin.

What is checked (the numbers are those of the paper)
  Part 1  Lemma 6: the definition of p_G, written out in coordinates, against the formula with matchings.
  Part 2  Known values: formula (1), K5, two graphs with a K5 minor and Example 3.25 of Jones and Potechin.
          The example after Conjecture 3: no simple M, and no vertex has degree two in both graphs, so every s_M is 1.
  Part 3  All pairs with at most 5 vertices and at most 5 edges in each graph: Theorem 2, Lemma 9, Proposition 10,
          Theorem 4, Proposition 15, and the sign of the value in all dimensions.
  Part 4  Lemma 11 for s + 2g <= 8, with power series in 2/n.
  Part 5  Lemmas 12, 13 and 14 for all balanced sets of edges in six examples.

All numbers are exact: integers, fractions, or polynomials in n with integer coefficients.
The last line is CONFIRMED if everything holds. Otherwise the program stops with an error.
"""
import json
import os
import time
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import isqrt

START = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))


def say(text):
    print("[%5.1f s] %s" % (time.time() - START, text), flush=True)


def need(condition, text):
    if not condition:
        raise SystemExit("ERROR: " + text)


# ----------------------------------------------------------------------------------------------------------
# 1. The value from the definition of p_G, by expanding everything in coordinates
# ----------------------------------------------------------------------------------------------------------
# A polynomial in x_1..x_n is a dictionary {exponent tuple: coefficient}.

def laplacian(p, n):
    out = {}
    for a, c in p.items():
        for i in range(n):
            if a[i] >= 2:
                b = a[:i] + (a[i] - 2,) + a[i + 1:]
                out[b] = out.get(b, 0) + c * a[i] * (a[i] - 1)
    return {a: c for a, c in out.items() if c}


def times_square_of_length(p, n):
    out = {}
    for a, c in p.items():
        for i in range(n):
            b = a[:i] + (a[i] + 2,) + a[i + 1:]
            out[b] = out.get(b, 0) + c
    return {a: c for a, c in out.items() if c}


def harmonic_part(a, n):
    """The harmonic polynomial of the form x^a - |x|^2 (...). It is found by the usual formula, and the two
    properties that define it are then checked."""
    k = sum(a)
    p, result, factor, step = {a: Fraction(1)}, {a: Fraction(1)}, Fraction(1), 0
    while True:
        p = laplacian(p, n)
        if not p:
            break
        step += 1
        factor *= Fraction(-1, 2 * step * (n + 2 * k - 2 - 2 * step))
        q = {b: c * factor for b, c in p.items()}
        for _ in range(step):
            q = times_square_of_length(q, n)
        for b, c in q.items():
            result[b] = result.get(b, 0) + c
    need(not laplacian(result, n), "the harmonic part is not harmonic")
    return {b: c for b, c in result.items() if c}


def sphere_moment(a, n):
    """E[x^a] for a uniformly random unit vector x."""
    if any(e % 2 for e in a):
        return Fraction(0)
    top = 1
    for e in a:
        for odd in range(1, e, 2):
            top *= odd
    bottom = 1
    for i in range(sum(a) // 2):
        bottom *= n + 2 * i
    return Fraction(top, bottom)


def value_from_definition(G, H, n):
    """Write every inner product as a sum over coordinates, so every edge gets a coordinate 1..n. At every vertex the
    monomial of G and the monomial of H are replaced by their harmonic parts, and the average is taken."""
    vertices = sorted({x for e in G + H for x in e})
    parts, table = {}, {}

    def average(a, b):
        if (a, b) not in table:
            for c in (a, b):
                if c not in parts:
                    parts[c] = harmonic_part(c, n)
            table[a, b] = sum(
                (x * y * sphere_moment(tuple(i + j for i, j in zip(s, t)), n)
                 for s, x in parts[a].items() for t, y in parts[b].items()), Fraction(0))
        return table[a, b]

    def exponents(edges, labels, v):
        e = [0] * n
        for (x, y), i in zip(edges, labels):
            if v in (x, y):
                e[i] += 1
        return tuple(e)

    side_h = [[exponents(H, s, v) for v in vertices] for s in product(range(n), repeat=len(H))]
    total = Fraction(0)
    for s in product(range(n), repeat=len(G)):
        side_g = [exponents(G, s, v) for v in vertices]
        for t in side_h:
            w = Fraction(1)
            for a, b in zip(side_g, t):
                w *= average(a, b)
                if not w:
                    break
            total += w
    return total


# ----------------------------------------------------------------------------------------------------------
# 2. The matching formula (Lemma 3.17 of Jones and Potechin)
# ----------------------------------------------------------------------------------------------------------

def degrees(edges):
    d = {}
    for u, v in edges:
        d[u] = d.get(u, 0) + 1
        d[v] = d.get(v, 0) + 1
    return d


def pairings(items):
    """All ways to split a list into pairs."""
    if not items:
        yield []
        return
    first = items[0]
    for i in range(1, len(items)):
        for rest in pairings(items[1:i] + items[i + 1:]):
            yield [(first, items[i])] + rest


def poly_mul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return r


def poly_value(p, n):
    r = 0
    for c in reversed(p):
        r = r * n + c
    return r


class Pair:
    """Lists all matching collections of a pair with equal degrees, once, and remembers what is needed later."""

    def __init__(self, G, H):
        self.G, self.H = [tuple(e) for e in G], [tuple(e) for e in H]
        self.edges = [(e, "G") for e in self.G] + [(e, "H") for e in self.H]
        self.d = degrees(self.G)
        need(self.d == degrees(self.H), "unequal degrees")
        self.m = len(self.G)
        self.vertices = sorted(self.d)
        self.ends = {v: [] for v in self.vertices}
        for i, ((u, v), _) in enumerate(self.edges):
            self.ends[u].append((i, 0))
            self.ends[v].append((i, 1))
        self.run()

    def kind(self, end):
        return self.edges[end[0]][1]

    def cycles(self, partner):
        """The cycles of a matching collection: for every cycle the list of ends through which it arrives."""
        seen, out = set(), []
        for i in range(len(self.edges)):
            if i in seen:
                continue
            walk, end = [], (i, 0)
            while end[0] not in seen:
                seen.add(end[0])
                other = (end[0], 1 - end[1])     # walk along the edge
                walk.append(other)
                end = partner[other]             # jump to the partner
            out.append(walk)
        return out

    def vertex(self, end):
        return self.edges[end[0]][0][end[1]]

    def run(self):
        choices = []
        for v in self.vertices:
            options = []
            for p in pairings(self.ends[v]):
                g = sum(1 for a, b in p if self.kind(a) == self.kind(b) == "G")
                options.append((p, g))
            choices.append(options)
        count, self.simple, self.mixed = {}, {}, []
        for choice in product(*choices):
            partner = {}
            for p, _ in choice:
                for a, b in p:
                    partner[a], partner[b] = b, a
            gs = tuple(g for _, g in choice)
            cyc = self.cycles(partner)
            count[gs, len(cyc)] = count.get((gs, len(cyc)), 0) + 1
            if not any(gs):
                self.mixed.append(cyc)
                if all(len({self.vertex(e) for e in w}) == len(w) for w in cyc):
                    self.simple[len(cyc)] = self.simple.get(len(cyc), 0) + 1
        # Z(n) = sum of n^cycles * product of weights, weight(d,g) = product over j = 1..g of -2j / (n+2d-2-2j).
        # All weights are put over the common denominator, the product over v and j <= d/2 of (n+2d-2-2j).
        numerator = [0]
        for (gs, c), number in count.items():
            p = [0] * c + [number]
            for v, g in zip(self.vertices, gs):
                d = self.d[v]
                for j in range(1, d // 2 + 1):
                    p = [x * -2 * j for x in p] if j <= g else poly_mul(p, [2 * d - 2 - 2 * j, 1])
            numerator += [0] * (len(p) - len(numerator))
            for i, x in enumerate(p):
                numerator[i] += x
        while numerator and numerator[-1] == 0:
            numerator.pop()
        self.numerator = numerator
        self.shift = sum(d // 2 for d in self.d.values())     # degree of the denominator

    def Z(self, n):
        bottom = 1
        for d in self.d.values():
            for j in range(1, d // 2 + 1):
                bottom *= n + 2 * d - 2 - 2 * j
        return Fraction(poly_value(self.numerator, n), bottom)

    def value(self, n):
        bottom = 1
        for d in self.d.values():
            for i in range(d):
                bottom *= n + 2 * i
        return self.Z(n) / bottom

    def blocked(self):
        """Is there a set X of vertices and a vertex v in X such that more than half of the edges between X and the rest
        are edges of G at v, or more than half are edges of H at v?"""
        for size in range(1, len(self.vertices)):
            for X in combinations(self.vertices, size):
                cut = [(e, c) for e, c in self.edges if (e[0] in X) != (e[1] in X)]
                for v in X:
                    for colour in "GH":
                        if 2 * sum(1 for e, c in cut if c == colour and v in e) > len(cut):
                            return True
        return False


# ----------------------------------------------------------------------------------------------------------
# 3. All small pairs
# ----------------------------------------------------------------------------------------------------------

def all_pairs(vertex_number, m):
    """All pairs with m edges in each graph and no isolated vertex, one from every isomorphism class
    (exchanging G and H counts as an isomorphism)."""
    lines = list(combinations(range(vertex_number), 2))
    by_degree = {}
    for G in combinations_with_replacement(lines, m):
        d = degrees(G)
        if len(d) == vertex_number:
            by_degree.setdefault(tuple(d[v] for v in range(vertex_number)), []).append(G)
    seen, out = set(), []
    for d, graphs in sorted(by_degree.items()):
        if list(d) != sorted(d, reverse=True):
            continue
        for i, G in enumerate(graphs):
            for H in graphs[i:]:
                best = None
                for p in permutations(range(vertex_number)):
                    a = tuple(sorted(tuple(sorted((p[u], p[v]))) for u, v in G))
                    b = tuple(sorted(tuple(sorted((p[u], p[v]))) for u, v in H))
                    key = min((a, b), (b, a))
                    if best is None or key < best:
                        best = key
                if best not in seen:
                    seen.add(best)
                    out.append(best)
    return out


def check_theorem(pair):
    """The leading term, and the bound (16 m^3)^m / n for the relative error, in many dimensions n >= 4m."""
    m, top = pair.m, max(pair.simple)
    need(len(pair.numerator) - 1 - pair.shift == top and pair.numerator[-1] == pair.simple[top], "leading term")
    for n in list(range(4 * m, 4 * m + 30)) + [10 ** e for e in (3, 6, 12, 25, 50)]:
        ratio = pair.value(n) * n ** (2 * m) / sum(x * Fraction(n) ** c for c, x in pair.simple.items())
        need(abs(ratio - 1) <= Fraction((16 * m ** 3) ** m, n), "error bound")


def never_negative_from(p, start):
    """Is the polynomial p nonnegative at all integers n >= start? As soon as p(k + x) has no negative coefficient,
    p is nonnegative from k on. The integers before k are tried one by one."""
    for k in range(start, 10 ** 4):
        shifted = list(p)
        for i in range(len(p)):
            for j in range(len(p) - 2, i - 1, -1):
                shifted[j] += k * shifted[j + 1]
        if all(c >= 0 for c in shifted):
            return True
        if poly_value(p, k) < 0:
            return False
    raise SystemExit("ERROR: no decision about the sign")


def is_square(x):
    return x >= 0 and isqrt(x.numerator) ** 2 == x.numerator and isqrt(x.denominator) ** 2 == x.denominator


def two_colourings(edges):
    """Number of ways to colour the vertices with two colours such that every edge gets both."""
    vertices = sorted({x for e in edges for x in e})
    return sum(1 for s in product((0, 1), repeat=len(vertices))
               if all(s[vertices.index(u)] != s[vertices.index(v)] for u, v in edges))


def signed_sum(pair, cyc):
    """The number s_M of Jones and Potechin: the sum of (-1)^|S| over all sets S of splitting vertices without a crossing."""
    total = 1
    for walk in cyc:
        places = {}
        for position, end in enumerate(walk):
            places.setdefault(pair.vertex(end), []).append(position)
        special = []
        for v, where in places.items():
            if len(where) == 2:
                i, j = where
                # the arc after the first visit starts with edge walk[i+1] and ends with edge walk[j]
                if pair.kind(walk[i + 1]) == pair.kind(walk[j]):
                    special.append((i, j))
        s = 0
        for r in range(len(special) + 1):
            for S in combinations(special, r):
                if not any(a < c < b < d or c < a < d < b for (a, b), (c, d) in combinations(S, 2)):
                    s += (-1) ** r
        total *= s
    return total


# ----------------------------------------------------------------------------------------------------------
# 4. Cumulants and blocks
# ----------------------------------------------------------------------------------------------------------

def set_partitions(items):
    if not items:
        yield []
        return
    for p in set_partitions(items[1:]):
        yield [[items[0]]] + p
        for i in range(len(p)):
            yield p[:i] + [[items[0]] + p[i]] + p[i + 1:]


class Cumulants:
    """The numbers t and q of the paper at one numerical value of n."""

    def __init__(self, n):
        self.n, self.memory = Fraction(n), {}

    def t(self, d, g):
        w = Fraction(1)
        for j in range(1, g + 1):
            w *= Fraction(-2 * j) / (self.n + 2 * d - 2 - 2 * j)
        return w

    def times(self, a, b):
        return a * b

    def minus(self, a, b):
        return a - b

    def q(self, s, g):
        """t(s+2g, g) is the sum over partitions of s mixed pairs, g pairs GG and g pairs HH into balanced blocks of the
        product of the q's of the blocks. The partition with one block gives q(s,g)."""
        if (s, g) not in self.memory:
            items = ["GH"] * s + ["GG"] * g + ["HH"] * g
            total = self.t(s + 2 * g, g)
            for p in set_partitions(list(range(len(items)))):
                sizes = [([items[i] for i in block].count("GH"), [items[i] for i in block].count("GG"),
                          [items[i] for i in block].count("HH")) for block in p]
                if len(p) > 1 and all(b == c for _, b, c in sizes):
                    w = self.t(0, 0)
                    for a, b, _ in sizes:
                        w = self.times(w, self.q(a, b))
                    total = self.minus(total, w)
            self.memory[s, g] = total
        return self.memory[s, g]


class SeriesCumulants(Cumulants):
    """The same with power series in h = 2/n in place of numbers. A series is the list of its first coefficients."""

    def __init__(self, length):
        self.length, self.memory = length, {}

    def t(self, d, g):
        # -2j / (n+2d-2-2j) = -jh / (1 + (d-1-j)h)
        w = [Fraction(1)] + [Fraction(0)] * (self.length - 1)
        for j in range(1, g + 1):
            w = self.times(w, [Fraction(0)] + [Fraction(-j) * (-(d - 1 - j)) ** k for k in range(self.length - 1)])
        return w

    def times(self, a, b):
        return [sum((a[i] * b[k - i] for i in range(k + 1)), Fraction(0)) for k in range(self.length)]

    def minus(self, a, b):
        return [x - y for x, y in zip(a, b)]


def z_and_k(pair, cumulants):
    """Z and K of a pair: sums over all configurations and over the connected ones."""
    n, choices = cumulants.n, []
    for v in pair.vertices:
        options = []
        for p in pairings(pair.ends[v]):
            kinds = [pair.kind(a) + pair.kind(b) for a, b in p]
            for blocks in set_partitions(list(range(len(p)))):
                w = Fraction(1)
                for block in blocks:
                    inside = [kinds[i] for i in block]
                    if inside.count("GG") != inside.count("HH"):
                        w = 0
                        break
                    w *= cumulants.q(inside.count("GH") + inside.count("HG"), inside.count("GG"))
                if w:
                    options.append((p, blocks, w))
        choices.append(options)
    total = connected = Fraction(0)
    for choice in product(*choices):
        partner, weight = {}, Fraction(1)
        for p, _, w in choice:
            weight *= w
            for a, b in p:
                partner[a], partner[b] = b, a
        cyc = pair.cycles(partner)
        number = {end[0]: k for k, walk in enumerate(cyc) for end in walk}
        group = list(range(len(cyc)))
        for p, blocks, _ in choice:
            for block in blocks:
                together = {group[number[p[i][0][0]]] for i in block}
                target = min(together)
                group = [target if x in together else x for x in group]
        weight *= n ** len(cyc)
        total += weight
        if len(set(group)) == 1:
            connected += weight
    return total, connected


def balanced_subsets(pair):
    full = len(pair.edges)
    for bits in range(1, 1 << full):
        chosen = [i for i in range(full) if bits >> i & 1]
        G = [pair.edges[i][0] for i in chosen if pair.edges[i][1] == "G"]
        H = [pair.edges[i][0] for i in chosen if pair.edges[i][1] == "H"]
        if degrees(G) == degrees(H):
            yield bits, G, H


# ----------------------------------------------------------------------------------------------------------

def main():
    with open(os.path.join(HERE, "examples.json")) as f:
        examples = json.load(f)
    with open(os.path.join(HERE, "pairs.json")) as f:
        stored = json.load(f)

    # Part 1
    checked = 0
    for ex in examples:
        for n in ex["check_definition_in_dimensions"]:
            a = value_from_definition([tuple(e) for e in ex["G"]], [tuple(e) for e in ex["H"]], n)
            need(a == Pair(ex["G"], ex["H"]).value(n), "definition and matching formula differ: " + ex["name"])
            checked += 1
    unequal = value_from_definition([(0, 1), (0, 1)], [(0, 1)], 3), value_from_definition([(0, 1), (1, 2)], [(0, 1), (0, 2)], 3)
    need(unequal == (0, 0), "unequal degrees must give zero")
    say("the matching formula agrees with the definition of p_G in %d cases; unequal degrees give zero" % checked)

    # Part 2
    need(Pair(examples[0]["G"], examples[0]["H"]).value(3) == Fraction(-2, 30375), "the K4 pair in dimension 3")
    for ex in examples:
        pair = Pair(ex["G"], ex["H"])
        need({str(c): x for c, x in pair.simple.items()} == ex["simple_matchings_by_cycles"], "simple matchings: " + ex["name"])
        need(pair.blocked() == ex["blocked"], "blocked: " + ex["name"])
        if pair.simple:
            check_theorem(pair)
        if "value" in ex:
            # an identity between rational functions: compare at more points than the degrees allow
            for n in range(2, 60):
                claimed = Fraction(1)
                for factor in ex["value"]["top"]:
                    claimed *= poly_value(factor, n)
                for factor in ex["value"]["bottom"]:
                    claimed /= poly_value(factor, n)
                need(pair.value(n) == claimed, "published value: " + ex["name"])
    say("the published values are right: K5, two graphs with a K5 minor, the doubled 4-cycle, the K4 pair (%d examples)" % len(examples))
    pair = Pair(examples[-1]["G"], examples[-1]["H"])
    need(sorted(pair.d.values()) == [1, 1, 1, 1, 1, 3] and len(pair.mixed) == 6 and not pair.simple, "the example after Conjecture 3")
    say("the example after Conjecture 3: PM(G,H) has 6 elements, none of them is simple, and no vertex has degree two")

    # Part 3
    totals = dict(pairs=0, simple=0, blocked=0, neither=0, negative3=0, sm=0, sm_nonzero=0, largest={})
    position = 0
    for vertex_number in range(2, 6):
        for m in range(1, 6):
            for G, H in all_pairs(vertex_number, m):
                pair = Pair(G, H)
                entry = stored[position]
                position += 1
                need([[list(e) for e in G], [list(e) for e in H], pair.numerator] == entry, "pairs.json differs")
                totals["pairs"] += 1
                k5 = len(set(G) | set(H)) == 10          # on five vertices: a K5 minor means all ten pairs of vertices are joined
                bl = pair.blocked()
                if bl:
                    need(not pair.numerator, "blocked, but the value is not zero")
                if k5:
                    need(not bl and not pair.simple and pair.numerator[-1] < 0, "K5 must be the exception")
                    totals["neither"] += 1
                else:
                    need(bl == (not pair.simple), "blocked must mean: no simple matching collection")
                    if bl:
                        totals["blocked"] += 1
                    else:
                        totals["simple"] += 1
                        check_theorem(pair)
                # dimensions 2, 3, 4
                need(pair.value(2) == Fraction(two_colourings(list(G) + list(H)), 4 ** m), "dimension 2")
                product_d = 1
                for d in pair.d.values():
                    product_d *= d + 1
                need(is_square(pair.value(4) * 4 ** m * product_d), "dimension 4")
                if not k5:
                    totals["negative3"] += pair.value(3) < 0
                    need(never_negative_from(pair.numerator, 4), "negative value in a dimension from 4 on")
                # the second conjecture: all M in PM(G,H), degrees at most 2
                if max(pair.d.values()) <= 2 and not k5:
                    best = max(pair.simple) if pair.simple else 0
                    splits = {}
                    for cyc in pair.mixed:
                        totals["sm"] += 1
                        for walk in cyc:
                            # a cycle with signed count not 0 can be divided into alternating circuits
                            inside = tuple(sorted(end[0] for end in walk))
                            if signed_sum(pair, [walk]) != 0 and inside not in splits:
                                splits[inside] = Pair([pair.edges[i][0] for i in inside if pair.edges[i][1] == "G"],
                                                      [pair.edges[i][0] for i in inside if pair.edges[i][1] == "H"]).simple
                                need(splits[inside], "a cycle with nonzero signed count cannot be divided")
                        if signed_sum(pair, cyc) != 0:
                            totals["sm_nonzero"] += 1
                            need(best >= len(cyc), "the conjecture on s_M fails")
    need(position == len(stored), "pairs.json has more entries")
    need(totals["sm"] == 479 and totals["sm_nonzero"] == 317, "the numbers of matching collections, all and with s_M not 0")
    say("all %(pairs)d pairs with at most 5 vertices and at most 5 edges in each graph: %(simple)d have a simple matching collection and the "
        "predicted leading term, %(blocked)d are blocked and have value zero, %(neither)d is neither (K5)" % totals)
    say("the error bound of Theorem 2 holds for them; without K5 the value is negative only in dimension 3, for %(negative3)d pairs" % totals)
    say("dimension 2: the value counts two-colourings; dimension 4: the value is a square up to the stated factor")
    say("s_M: %(sm)d matching collections, %(sm_nonzero)d with s_M not 0, all of them have a simple one with at least as many cycles" % totals)

    # Part 4
    series = SeriesCumulants(9)
    for size in range(1, 9):
        for g in range(size // 2 + 1):
            need(not any(series.q(size - 2 * g, g)[:size - 1]), "the order of q(%d,%d)" % (size - 2 * g, g))
    for n in range(2, 40):
        c = Cumulants(n)
        need(c.q(0, 1) == Fraction(-2, n) and c.q(1, 1) == Fraction(4, n * (n + 2)) and
             c.q(0, 2) == Fraction(-16 * (3 * n + 4), n ** 2 * (n + 2) * (n + 4)) and c.q(2, 0) == 0, "small cumulants")
    say("the local cumulants q(s,g) have order n^-(s+2g-1) for s+2g <= 8, and the small ones are as stated")

    # Part 5
    cumulants = Cumulants(10 ** 6 + 3)
    sets = zero = 0
    for ex in examples:
        if not ex["check_blocks"]:
            continue
        pair = Pair(ex["G"], ex["H"])
        z, k = {}, {}
        for bits, G, H in balanced_subsets(pair):
            part = Pair(G, H)
            z[bits], k[bits] = z_and_k(part, cumulants)
            need(z[bits] == part.Z(cumulants.n), "sum over configurations")
            need(abs(k[bits]) < 100 * cumulants.n, "K is not of order n")
            if part.blocked():
                need(k[bits] == 0, "K of a blocked set is not zero")
                zero += 1
            if part.simple == {1: 1} and all(d == 1 for d in part.d.values()):
                need(k[bits] == cumulants.n, "K of an alternating circuit is not n")
            sets += 1
        sums = {0: Fraction(1)}
        for bits in sorted(k):
            low = bits & -bits
            sums[bits] = sum((k[b] * sums[bits ^ b] for b in k if b & low and b | bits == bits and (bits ^ b) in sums), Fraction(0))
            need(sums[bits] == z[bits], "sum over partitions into balanced sets")
    say("block expansion: checked for all %d balanced edge sets of the examples; K = 0 for the %d blocked ones" % (sets, zero))
    print("CONFIRMED")


if __name__ == "__main__":
    main()
