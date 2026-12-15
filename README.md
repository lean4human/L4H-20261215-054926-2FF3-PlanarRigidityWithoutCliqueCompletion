# A planar counterexample without minimality

## Original statement

Its only triangle is $\{1,4,8\}$. No missing edge can start a $K_4$ completion, so the graph is not weakly saturated. Every planar realization in general position has rigidity rank $15$.

## Source or original work

Oren Dubin and Yuval Peled, arXiv 2612.01128v1, Example 4.3.

## Definitions and assumptions

Take the complete bipartite graph on $\{0,1,2,3\}$ and $\{4,5,6,7\}$, remove the edge between $0$ and $4$, and add vertex $8$ adjacent exactly to $0,1,4$.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

On the structure of minimally weakly saturated graphs for cliques

https://arxiv.org/pdf/2612.01128v1

File SHA-256: 51c21ee4707a66bd6eb135613aa00a86d2664fbfb0854def745dc75ebb2b794b

p. 14, Example 4.3

Example 4.3. To see why Theorem 1.5 requires minimality, start with K4,4 with parts
A,B, delete an edge xy with x∈A and y ∈B, and add a vertex v adjacent to x,y and
a third vertex z ∈A. The resulting graph Ghas only one triangle, vyz, so it contains no
copy of K4 minus an edge. Thus K4-percolation cannot start.
To see that every general-position realization of Gin the plane is infinitesimally rigid,
