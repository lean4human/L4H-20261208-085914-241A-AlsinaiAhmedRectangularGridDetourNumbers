# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The Lower and Upper Detour Different-Distance Numbers of Rectangular Grid Graphs (Alsinai–Ahmed, Problem 4.3)

## Original statement

    For $m,n\ge2$, let $G_{m,n}=P_m\square P_n$. Its vertices are $(i,j)$ with $0\le i<m$ and $0\le j<n$. Two vertices are adjacent when one coordinate agrees and the other differs by one.
    
    The detour distance $D_G(u,v)$ is the number of edges in a longest simple path from $u$ to $v$, with $D_G(u,u)=0$. The geodesic distance $d_G(u,v)$ uses a shortest path. A nonempty proper vertex set $S$ is a detour different-distance set (DDD set) when for each $w\notin S$, the detour distances $D_G(w,u)$ for $u\in S$ are pairwise distinct. Such a set is maximal if no DDD set properly contains it. The lower number $\mathrm{dd}_D(G)$ and the upper number $\mathrm{DD}_D(G)$ are the least and greatest cardinalities of these inclusion-maximal sets.
    
    Show for every $m,n\ge2$ that
    $$
    \mathrm{dd}_D(G_{m,n})=\mathrm{DD}_D(G_{m,n})=2.
    $$
    Thus at least one inclusion-maximal DDD set has size two, and every inclusion-maximal DDD set has size two.
    
    Theorem 2.10(i) gives the value two for both numbers when $\min(m,n)=2$, since $P_k\square P_2$ is the ladder $L_k$ for $k\ge2$. With a one-vertex factor and $k=\max(m,n)\ge2$, the product is the path $P_k$. For $k\ge3$, Theorems 2.1(i) and 1.4(i) give the upper number $k-1$ and the lower number $k-1$ if $k-1$ is a power of two, or $(k-1)/r+1$ otherwise, with $r$ the largest odd prime divisor of $k-1$. For $P_2$, both numbers are one by Definition 1.1. The one-vertex graph is outside the paper's order range.

## Source or original work

    Ammar Alsinai and Hanan Ahmed, Detour different-distance sets in graphs, arXiv:2611.26653v1 (2026), DOI 10.48550/arXiv.2611.26653. §4, p. 13, Problem 4.3, the clause asking for both numbers for grids. Definition 1.1 and inclusion-maximality are on pp. 1–2.

## Definitions and assumptions

    Use finite simple connected rectangular grids $P_m\square P_n$, where $m,n$ are integers with $m,n\ge2$ and $P_k$ has $k$ vertices. The paper uses the word “grids” without specifying the dimensions.
