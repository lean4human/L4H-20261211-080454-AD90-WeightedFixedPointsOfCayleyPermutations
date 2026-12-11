# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Weighted fixed points of Cayley permutations

## Original statement

    For each positive integer $n$, let $[n]=\{1,\ldots,n\}$. A Cayley permutation of length $n$ is a function $w\colon[n]\to[n]$ whose image is $[k]=\{1,\ldots,k\}$ for some $1\le k\le n$. Write $\operatorname{Cay}[n]$ for the set of all such functions and $w_i=w(i)$. The fixed-point set is $\operatorname{fix}(w)=\{i\in[n]:w_i=i\}$.
    
    Prove that for every integer $n\ge 1$,
    $$
    \frac{1}{n}\sum_{w\in\operatorname{Cay}[n]}\sum_{i=1}^{n} w_i
    =
    \sum_{w\in\operatorname{Cay}[n]}\sum_{i\in\operatorname{fix}(w)}i.
    $$

## Source or original work

    Giulio Cerbai, Anders Claesson, Dana C. Ernst and Hannah Golab. Pattern-avoiding Cayley permutations via combinatorial species. Australasian Journal of Combinatorics, volume 94, issue 2, 2026, pages 267–299. Section Seven, second equality of Conjecture Seven dot Four, printed page 293. The lead-in announcing two conjectured equalities is on printed page 292.

## Definitions and assumptions

    The length $n$ is positive. Both sums over $\operatorname{Cay}[n]$ include all possible maximum letters. Each fixed point contributes its one-based position.
