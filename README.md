# Planar graphs and spherical inner product polynomials

By Dylan Ireland, December 2026. Not peer reviewed. Corrections are welcome: please open an issue.

The paper is on Hexagon: [hexagon:2612.07355](https://hexagonmath.org/2612.07355).

In a paper presented at the conference ITCS 2022, Chris Jones and Aaron Potechin conjectured that a certain
average over random directions can be found, in spaces of many dimensions, by counting how a network can
be cut into loops. They conjectured this for networks that can be drawn in the plane without crossings.
[The paper here](paper.tex) proves it. The proof also covers a second conjecture from the same work.

## What was asked

Take a network of points and connections. Every connection is red or blue, and two points may be joined by
more than one connection. Now give every point a random direction, that is a random arrow of length 1, in a
space of n dimensions. Two arrows have an inner product, a number between -1 and 1 that says how far they
point the same way.

Multiply the inner products along all red connections. Jones and Potechin take the harmonic part of this
product at every point, which removes everything that already comes from simpler products. The result is
the red quantity. The blue quantity is made in the same way from the blue connections. The question is:
what is the average of red times blue?

The answer uses loops that change color at every point they pass and visit no point twice. Suppose that the
network has m red and m blue connections. Go through all ways to cut the whole network into such loops, and add n^c for a
way with c loops. The conjecture says that for large n the average is close to this sum divided by n^(2m),
if the network is planar (it can be drawn without crossings) and small compared with n. If there is no way
to cut the network, the average is exactly 0.

## The answer

The conjecture is true, and a little more holds:

- It is enough that the network has no K5 minor. This means that one cannot get five points that are all
  joined to each other by deleting and contracting connections. Every planar network has this property.
- If there is no way to cut the network into loops, the average is 0 in every dimension from 2 on.
- Otherwise, for m >= 1 and n >= 4m, the relative error of the prediction is at most (16 m^3)^m / n.

## An example

Take four points 0, 1, 2, 3. The red connections form the loop 0-1-2-3-0 and the blue ones the loop
0-1-3-2-0. Here m = 4. There are two ways to cut the network:

- into two loops: 0-1-3-2-0 with the colors red, blue, red, blue, and 0-1-2-3-0 with the colors blue, red,
  blue, red;
- into three loops: the red and the blue connection between 0 and 1, the red and the blue connection
  between 2 and 3, and the loop 1-2-0-3-1 with the colors red, blue, red, blue.

So the prediction is (n^3 + n^2) / n^8. The exact average is

    (n-1)(n-2)(n^2-12) / (n^6 (n+2)^3)

and the quotient of the two tends to 1 when n grows. In dimension 3 the exact value is -2/30375, a
negative number. So "never negative for planar networks", as the abstract of Jones and Potechin puts it
without a condition on n, fails in dimension 3. This was found earlier by others, see the credits below.
The conjecture itself is about large n, and this example does not contradict it.

Five points that are all joined to each other, with a red loop and a blue loop through all of them, show
that some condition on the network is needed. There is no way to cut this network, but the average is not 0
in dimension 3 and in all dimensions from 5 on. This example is due to Jones and Potechin.

## The idea of the proof

Suppose that the network cannot be cut into loops that change color at every point. A theorem of Fleischner
and Frank then gives a bottleneck: the points can be divided into two sides so that more than half of the
connections between the sides have the same color and meet in one point. Averaging over the arrows on the
other side of the bottleneck gives 0, because the harmonic part leaves nothing over. The rest of the proof
splits the exact formula of Jones and Potechin into pieces, and this first step shows that all pieces
vanish that do not fit the prediction.

## Check it

    python3 verify.py

This needs Python 3.8 or later, no other packages and about ten seconds. The last line has to be CONFIRMED.
The program lists all networks with at most five points and at most five connections of each color in which
every point has as many red as blue connections. There are 160, not counting copies that differ only in the
names of the points or by an exchange of the colors. For 148 of them the count predicts the average, for 11
there is no way to cut and the average is 0, and the last one is the example with five points above.

    python3 second_check.py

This program shares no code with the first one and uses other methods. It also tests 300 random
networks, among them larger ones. Its last line has to be CONFIRMED too.

The programs test small cases. They do not prove the theorem, and the proof in the paper does not use a
computer.

## Files

- [paper.tex](paper.tex): the paper with all proofs. Compile it with pdflatex, two runs.
- [verify.py](verify.py) and [second_check.py](second_check.py): the two programs.
- [examples.json](examples.json) and [pairs.json](pairs.json): the examples and the 160 networks, as plain
  lists of connections.

## Status

Not peer reviewed. A search on 24 December 2026 found no earlier proof or disproof of the two conjectures.
The acknowledgments of the paper say how it was made.

One question stays open: can the average be negative for a planar network in a dimension from 5 on? For
the 160 small networks it cannot. In dimensions 2 and 4 it is never negative, for any network.

## Credits

- The polynomials, the exact formula, both conjectures and the example with five points are due to Jones
  and Potechin [1, 2].
- The circuit theorems are due to Fleischner and Frank [3] for planar graphs and to Fan and Zhang [4] for
  graphs without a K5 minor.
- The example with four points was posted on the site Left to Solve [5] by the user marcusbuffett on 29
  November 2026, with its value in dimension 3 and a formal proof that it is negative. The user dnsll0507
  gave a formula equivalent to the one above on 30 November.

1. C. Jones and A. Potechin, [Almost-orthogonal bases for inner product
   polynomials](https://doi.org/10.4230/LIPIcs.ITCS.2022.89), ITCS 2022. Full version:
   [arXiv:2107.00216](https://arxiv.org/abs/2107.00216). The conjectures are 3.21 and 3.36 there.
2. C. Jones, [Symmetrized Fourier Analysis of Convex Relaxations for Combinatorial Optimization
   Problems](https://doi.org/10.6082/uchicago.4750), Ph.D. thesis, University of Chicago, 2022.
3. H. Fleischner and A. Frank, [On circuit decomposition of planar Eulerian
   graphs](https://doi.org/10.1016/0095-8956(90)90080-J), *J. Combin. Theory Ser. B* 50 (1990), 245-253.
4. G. Fan and C.-Q. Zhang, [Circuit decompositions of Eulerian
   graphs](https://doi.org/10.1006/jctb.1999.1923), *J. Combin. Theory Ser. B* 78 (2000), 1-23.
5. Left to Solve, [problem arxiv-2107.00216](https://lefttosolve.com/p/arxiv-2107.00216).

The paper has the full list of references.

## License and citation

Programs: MIT License. Paper, text and data: CC BY 4.0. See [LICENSE](LICENSE) and
[LICENSE-TEXT.md](LICENSE-TEXT.md). To cite this work, use [CITATION.cff](CITATION.cff).
