#!/usr/bin/env python3
"""Second check of the main claims, by another method and without any code of verify.py.

Run:  python3 second_check.py [seed]      (Python 3, no extra packages, well under one minute)

What is different here
  - verify.py lists all matching collections of a pair and adds them up. This program removes one vertex after the other.
    What it remembers after some vertices are gone is only how the loose ends that are left are joined, and equal states are merged.
    This reaches larger graphs. It works with exact fractions at chosen numerical values of the dimension n.
  - verify.py finds simple matching collections among all of them. This program never looks at matchings for that. It splits the edges
    into circuits that alternate between G and H, by a search over the circuits through the first free edge.
  - The graphs are not only the small ones from the data file but also random planar graphs with up to 9 vertices and random
    bipartite graphs, most of them not planar.

What is not checked here: the error bound of Theorem 2. For the random graphs the program tests the leading term at one large n, or, if
there is no way to split the edges, that the value is 0 for four values of n.

An edge is a triple (u, v, colour) with colour 0 for G and 1 for H.
"""
import json
import os
import random
import sys
from fractions import Fraction
from itertools import permutations, product

HERE = os.path.dirname(os.path.abspath(__file__))


def require(ok, *what):
    if not ok:
        print("ERROR", *what)
        sys.exit(1)


# ---------------------------------------------------------------- the value of a pair in dimension n

def matchings_of(ends):
    if not ends:
        return [()]
    out = []
    for i in range(1, len(ends)):
        for rest in matchings_of(ends[1:i] + ends[i + 1:]):
            out.append(((ends[0], ends[i]),) + rest)
    return out


def removal_order(edges):
    """Take next the vertex that leaves the fewest edges with one end gone."""
    at = {}
    for i, (u, v, _) in enumerate(edges):
        at.setdefault(u, set()).add(i)
        at.setdefault(v, set()).add(i)
    order, half = [], set()
    while at:
        v = min(at, key=lambda x: (len(half ^ at[x]), x))
        half ^= at.pop(v)
        order.append(v)
    return order


def value(edges, n):
    """E[p_G p_H] in dimension n (an integer). All sums are done with integers, over one common denominator."""
    ends = {}
    for i, (u, v, _) in enumerate(edges):
        ends.setdefault(u, []).append(2 * i)
        ends.setdefault(v, []).append(2 * i + 1)
    states = {tuple(sorted((2 * i, 2 * i + 1) for i in range(len(edges)))): 1}
    bottom = 1
    for v in removal_order(edges):
        here = ends[v]
        d = len(here) // 2
        require(sum(edges[e // 2][2] for e in here) == d == len(here) - d, "unequal degrees")
        for i in range(d):
            bottom *= n + 2 * i
        weight = [1] * (d // 2 + 1)
        for j in range(1, d // 2 + 1):
            bottom *= n + 2 * d - 2 - 2 * j
            weight = [w * (-2 * j if j <= g else n + 2 * d - 2 - 2 * j) for g, w in enumerate(weight)]
        options = [(p, sum(1 for a, b in p if edges[a // 2][2] == edges[b // 2][2] == 0)) for p in matchings_of(here)]
        after = {}
        for state, amount in states.items():
            far = {}
            for a, b in state:
                far[a], far[b] = b, a
            for p, g in options:
                link, x = dict(far), amount * weight[g]
                for a, b in p:
                    if link[a] == b:
                        x *= n                      # a closed walk is finished
                    else:
                        c, e = link[a], link[b]
                        link[c], link[e] = e, c
                    del link[a], link[b]
                key = tuple(sorted((a, b) for a, b in link.items() if a < b))
                after[key] = after.get(key, 0) + x
        states = {k: x for k, x in after.items() if x}
    return Fraction(states.get((), 0), bottom)


# ---------------------------------------------------------------- decompositions into alternating circuits

def decompositions(edges):
    """{number of circuits: number of ways to split the edge set into that many alternating circuits}"""
    known = {0: {0: 1}}

    def closing(first, free):
        """bit masks of all alternating circuits through the edge first inside free"""
        start, v, colour = edges[first]
        found = []
        stack = [(v, 1 - colour, 1 << first, {v})]
        while stack:
            at, wanted, used, visited = stack.pop()
            for i, (a, b, c) in enumerate(edges):
                if c != wanted or used >> i & 1 or not free >> i & 1 or at not in (a, b):
                    continue
                to = b if at == a else a
                if to == start:
                    if c != colour:
                        found.append(used | 1 << i)
                elif to not in visited:
                    stack.append((to, 1 - wanted, used | 1 << i, visited | {to}))
        return found

    def count(free):
        if free not in known:
            first = (free & -free).bit_length() - 1
            total = {}
            for circuit in closing(first, free):
                for k, x in count(free ^ circuit).items():
                    total[k + 1] = total.get(k + 1, 0) + x
            known[free] = total
        return known[free]

    return dict(count((1 << len(edges)) - 1))


# ---------------------------------------------------------------- dimensions 2 and 4

def value_in_dimension_2(edges):
    """2^(number of components) / 4^m if the graph is bipartite, otherwise 0"""
    neighbours = {}
    for u, v, _ in edges:
        neighbours.setdefault(u, []).append(v)
        neighbours.setdefault(v, []).append(u)
    side, parts = {}, 0
    for s in neighbours:
        if s in side:
            continue
        parts += 1
        side[s] = 0
        todo = [s]
        while todo:
            x = todo.pop()
            for y in neighbours[x]:
                if y not in side:
                    side[y] = 1 - side[x]
                    todo.append(y)
                elif side[y] == side[x]:
                    return Fraction(0)
    return Fraction(2 ** parts, 4 ** (len(edges) // 2))


def value_in_dimension_4(edges):
    """W^2 / (4^m times the product of d(v)+1). W is the average over all M in PM(G,H) of the product over its cycles of 2 or -2.
    The sign of a cycle of length L is (-1)^(L/2 + number of its edges that are walked from their second to their first vertex)."""
    red, blue = {}, {}
    for i, (u, v, c) in enumerate(edges):
        for x, end in ((u, 2 * i), (v, 2 * i + 1)):
            (blue if c else red).setdefault(x, []).append(end)
    total, number = 0, 0
    for choice in product(*[list(permutations(blue[v])) for v in red]):
        jump = {}
        for v, order in zip(red, choice):
            for a, b in zip(red[v], order):
                jump[a], jump[b] = b, a
        left, term = set(range(len(edges))), 1
        while left:
            end, length, back = 2 * min(left), 0, 0
            while end // 2 in left:
                left.discard(end // 2)
                length += 1
                back += end % 2
                end = jump[end ^ 1]
            term *= 2 * (-1) ** (length // 2 + back)
        total += term
        number += 1
    bottom = 4 ** (len(edges) // 2)
    for v in red:
        bottom *= len(red[v]) + 1
    return Fraction(total, number) ** 2 / bottom


# ---------------------------------------------------------------- random graphs

def random_triangulation(k):
    """edges of a random planar graph: put every new vertex into a face of what is there"""
    faces = [(0, 1, 2), (0, 1, 2)]
    out = [(0, 1), (0, 2), (1, 2)]
    for v in range(3, k):
        a, b, c = faces.pop(random.randrange(len(faces)))
        out += [(a, v), (b, v), (c, v)]
        faces += [(a, b, v), (a, c, v), (b, c, v)]
    return out


def make_even(chosen, lines):
    """add edges from lines, along paths, until all degrees are even"""
    chosen = list(chosen)
    while True:
        degree = {}
        for u, v in chosen:
            degree[u] = degree.get(u, 0) + 1
            degree[v] = degree.get(v, 0) + 1
        odd = [x for x in degree if degree[x] % 2]
        if not odd:
            return chosen
        before, todo = {odd[0]: None}, [odd[0]]
        for x in todo:
            for u, v in random.sample(lines, len(lines)):
                for a, b in ((u, v), (v, u)):
                    if a == x and b not in before:
                        before[b] = a
                        todo.append(b)
        x = odd[1]
        while before[x] is not None:
            chosen.append((before[x], x))
            x = before[x]


def alternate_colours(chosen):
    """Colour the edges alternately along random closed walks that use every edge once. Then G and H have equal degrees.
    Returns None if some component has an odd number of edges."""
    free = {}
    for i, (u, v) in enumerate(chosen):
        free.setdefault(u, []).append(i)
        free.setdefault(v, []).append(i)
    for x in free:
        random.shuffle(free[x])
    used, out = set(), []
    for s in list(free):
        stack, walk = [(s, None)], []
        while stack:
            x, came = stack[-1]
            while free[x] and free[x][-1] in used:
                free[x].pop()
            if free[x]:
                i = free[x].pop()
                used.add(i)
                u, v = chosen[i]
                stack.append((v if x == u else u, i))
            else:
                stack.pop()
                if came is not None:
                    walk.append(came)
        if len(walk) % 2:
            return None
        out += [(chosen[i][0], chosen[i][1], k % 2) for k, i in enumerate(walk)]
    return out


def acceptable(edges, largest):
    degree = {}
    for u, v, c in edges:
        for x in (u, v):
            degree.setdefault(x, [0, 0])[c] += 1
    require(all(a == b for a, b in degree.values()), "colouring is not balanced")
    return max(a for a, _ in degree.values()) <= largest


BIG = 10 ** 15 + 37


def theorem_holds(edges):
    """no decomposition: value 0 in several dimensions; otherwise the predicted leading term.
    Returns (is there a decomposition)."""
    ways = decompositions(edges)
    m = len(edges) // 2
    if not ways:
        require(all(value(edges, n) == 0 for n in (2, 3, 5, BIG)), "value should be zero", edges)
        return False
    ratio = value(edges, BIG) * Fraction(BIG) ** (2 * m) / sum(x * Fraction(BIG) ** k for k, x in ways.items())
    require(abs(ratio - 1) < Fraction(10 ** 6, BIG), "leading term", edges, float(ratio))
    return True


def main():
    random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 2026)

    # published values and the examples of the paper
    examples = json.load(open(os.path.join(HERE, "examples.json")))
    for ex in examples:
        edges = [(u, v, 0) for u, v in ex["G"]] + [(u, v, 1) for u, v in ex["H"]]
        require({str(k): x for k, x in decompositions(edges).items()} == ex["simple_matchings_by_cycles"], ex["name"])
        if "value" in ex:
            for n in (2, 3, 4, 5, 11, 1000):
                q = Fraction(1)
                for part, sign in (("top", 1), ("bottom", -1)):
                    for f in ex["value"][part]:
                        q *= Fraction(sum(c * n ** i for i, c in enumerate(f))) ** sign
                require(value(edges, n) == q, "published value", ex["name"], n)
        require(value(edges, 2) == value_in_dimension_2(edges), "dimension 2", ex["name"])
        require(value(edges, 4) == value_in_dimension_4(edges), "dimension 4", ex["name"])
    print("%d examples: published values, decompositions, dimensions 2 and 4" % len(examples), flush=True)

    # the polynomials that verify.py stores for all small pairs
    pairs = json.load(open(os.path.join(HERE, "pairs.json")))
    for G, H, numerator in pairs:
        edges = [(u, v, 0) for u, v in G] + [(u, v, 1) for u, v in H]
        degree = {}
        for u, v in G:
            degree[u] = degree.get(u, 0) + 1
            degree[v] = degree.get(v, 0) + 1
        for n in (2, 3, 4, 6, 9, 101) if max(degree.values()) <= 4 else (3, 101):
            q = Fraction(sum(c * n ** i for i, c in enumerate(numerator)))
            for d in degree.values():
                for j in range(1, d // 2 + 1):
                    q /= n + 2 * d - 2 - 2 * j
                for i in range(d):
                    q /= n + 2 * i
            require(value(edges, n) == q, "stored polynomial", G, H, n)
        require(value(edges, 2) == value_in_dimension_2(edges), "dimension 2", G, H)
        if max(degree.values()) <= 4:
            require(value(edges, 4) == value_in_dimension_4(edges), "dimension 4", G, H)
    print("%d small pairs: the stored polynomials, dimensions 2 and 4" % len(pairs), flush=True)

    # random planar pairs
    done = with_way = 0
    while done < 200:
        k = random.randint(4, 9)
        lines = random_triangulation(k)
        edges = alternate_colours(make_even([random.choice(lines) for _ in range(random.randint(4, 14))], lines))
        if edges is None or len(edges) > 20 or not acceptable(edges, 3):
            continue
        done += 1
        with_way += theorem_holds(edges)
    print("%d random planar pairs: %d with a simple matching collection and the predicted leading term, %d with value zero"
          % (done, with_way, done - with_way), flush=True)

    # random bipartite pairs: there is always a decomposition
    done = 0
    while done < 100:
        a, b = random.randint(3, 5), random.randint(3, 5)
        lines = [(x, 10 + y) for x in range(a) for y in range(b)]
        edges = alternate_colours(make_even(random.sample(lines, random.randint(5, len(lines))), lines))
        if edges is None or len(edges) > 20 or not acceptable(edges, 3):
            continue
        done += 1
        require(theorem_holds(edges), "a bipartite pair without a decomposition", edges)
    print("%d random bipartite pairs: all have a simple matching collection and the predicted leading term" % done, flush=True)
    print("CONFIRMED")


if __name__ == "__main__":
    main()
