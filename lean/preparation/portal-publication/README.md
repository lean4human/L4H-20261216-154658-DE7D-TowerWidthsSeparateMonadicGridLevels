# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Tower widths separating the monadic hierarchy

## Original statement

    For every $j\ge 1$ there is a positive integer function $f$ of $j$-fold exponential growth such that the grids of dimensions $h\times f(h)$ are definable in $\Sigma_j$ but not in $\Sigma_{j-1}$.

## Source or original work

    The Garden describes the tower-width construction of Matz, Schweikardt and Thomas. Their Theorems 4 and 5 prove a lower-level growth restriction and give a matching higher-level definition of the exact-width language. For each fixed number of steps, the construction's extra multiplicative factor can be absorbed into a linear rescaling of the input to the iterated exponential.

## Definitions and assumptions

    Take nonempty one-letter grids with horizontal and vertical successors. Put $T_0(x)=x$ and $T_{i+1}(x)=2^{T_i(x)}$. For a fixed integer $C\ge 1$ and all sufficiently large $h$, require $T_j(\lfloor h/C\rfloor)\le f(h)\le T_j(Ch)$.
