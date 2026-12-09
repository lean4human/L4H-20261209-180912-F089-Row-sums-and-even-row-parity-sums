# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Row sums and even-row parity sums

## Original statement

    With $T_m(n,k)$ the step-$m$ triangle and $R_{m,n}(y)=\sum_{k=1}^nT_m(n,k)y^{k-1}$: for every real $m$ and $n\ge1$, $S_n(m):=\sum_{k=1}^nT_m(n,k)=\prod_{j=0}^{n-2}(mj+2)$ (so $S_1=1$). For every even $n\ge2$, $R_{m,n}(-1)=0$, and the sums of $T_m(n,k)$ over odd $k$ and over even $k$ both equal $\tfrac12S_n(m)$.

## Source or original work

    Mathesis: chen-chen-step-m-eulerian-parity-positivity, version 2.
    Original manuscript: https://github.com/mathesis-papers/10.5281-zenodo.23957559-proof-of-chen-and-chen-s-parity-positivity-conjectures-oeis-a392664-a392666/blob/5e6b50fb67533d9e4dbd25f0b023f2d046681c36/manuscript/note.tex
    Statement location: quote_1: bytes 5900..6174 sha256 8a88db4f331108ee034d76f4661e39b9411c4d155ebc5c796d6995be66ff1168
    Mathesis target: mathesis-papers/10.5281-zenodo.23957559-proof-of-chen-and-chen-s-parity-positivity-conjectures-oeis-a392664-a392666/direct-be8d4b0d814f75f8e8f1f4d8
    Source SHA-256: 171cb57c3fa75be5c5002c77eedd341ee31d6a5485df6247df6b96c2570b38c2
    Target SHA-256: 2bc5c1616926f1dccf80798a7c2ab7954fff2b7bc5b79d35142965439a06e405
    Public package SHA-256: dd1b56fb8c034b4cf227372928108c1f0ae0f73f626c5352517ac77e43238fa2

## Definitions and assumptions

    definitions: $T_m(n,k)$ as defined by the note's recurrence; $R_{m,n}(y)=\sum_{k=1}^nT_m(n,k)y^{k-1}$; $S_n(m)=\sum_{k=1}^nT_m(n,k)$.
    
    domains: $m\in\mathbb R$; $n\in\mathbb N$, $n\ge1$.
    
    quantifiers: For all real $m$: for all $n\ge1$, $S_n(m)=\prod_{j=0}^{n-2}(mj+2)$ (empty product $=1$ at $n=1$); and for all even $n\ge2$, $R_{m,n}(-1)=0$ and the odd-index and even-index sums both equal $S_n(m)/2$.
    
    assumptions: None beyond $m$ real; $n\ge1$ (rows start at 1), even $n$ for the second part.
    
    boundaries: $n=1$: $S_1=1$ matches the empty product. $n=2$: $S_2=2$. 'Even $n$' is read as positive even $n$, since row 0 does not exist.
    
    nonvacuity: Holds for all real $m$, e.g. $m=1$: $S_n=n!$, Eulerian numbers.
    
    prerequisites: Reflection symmetry $T_m(n,k)=T_m(n,n+1-k)$; summation of the recurrence.
