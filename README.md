# Tower widths separating the monadic hierarchy

## Original statement

For every $j\ge 1$ there is a positive integer function $f$ of $j$-fold exponential growth such that the grids of dimensions $h\times f(h)$ are definable in $\Sigma_j$ but not in $\Sigma_{j-1}$.

## Source or original work

The Garden describes the tower-width construction of Matz, Schweikardt and Thomas. Their Theorems 4 and 5 prove a lower-level growth restriction and give a matching higher-level definition of the exact-width language. For each fixed number of steps, the construction's extra multiplicative factor can be absorbed into a linear rescaling of the input to the iterated exponential.

## Definitions and assumptions

Take nonempty one-letter grids with horizontal and vertical successors. Put $T_0(x)=x$ and $T_{i+1}(x)=2^{T_i(x)}$. For a fixed integer $C\ge 1$ and all sufficiently large $h$, require $T_j(\lfloor h/C\rfloor)\le f(h)\le T_j(Ch)$.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

MSO alternation hierarchy over pictures

https://web.archive.org/web/20241013100216id_/http://www.openproblemgarden.org/op/mso_alternation_hierarchy_over_pictures

File SHA-256: d17c12f9d590de477cb15778ed8c60990ca95d7efebc62eb083d2459f76dbc36

Open Problem Garden, node 37448, Discussion, tower witnesses

The proof of this hierarchy strictness is essentially based on the fact that, for any positive integer $ k $,  there is a function $ f_k: \mathbb{N}\to \mathbb{N} $ (defined as a fixed height tower of exponentials) such that the set of rectangular grids of format $ n\times f_k(n) $ (i.e, of width $ n $ and length $ f_k(n) $) can be defined by some $ \Sigma_k $ MSO sentence but cannot be defined by some $ \Sigma_{k-1} $ MSO sentence.
