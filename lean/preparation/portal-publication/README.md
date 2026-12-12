# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A structural explanation of the minimum abelian Cayley host order of H

## Original statement

    Give a structural argument that the graph $H$ has no induced embedding into any abelian Cayley graph of order $24$ through $35$. The graph $H$ has sixteen vertices. It is obtained by joining one new vertex to the subdivision vertex in each of three disjoint copies of $K_4$ with one edge subdivided.
    
    The proof of Theorem 5.1 already rules out orders below $24$ without computer assistance. Theorem 4.22 gives a host of order $36$ in $\mathbb{Z}_2 \times \mathbb{Z}_{18}$. The checked SAT computations establish $\eta(H)=36$. Explain the exclusion of the remaining orders through the structure of $H$ and its potential abelian Cayley hosts, independently of the exhaustive SAT search in the paper.

## Source or original work

    Rigobert Fokam Souop and Laurent Bitjoka, Degree deficiency, rigidity and a spectral obstruction for induced embeddings into abelian Cayley graphs, arXiv preprint version one, 28 November 2026. Section Eight, Problem Two, the structural question for the cubic graph H.

## Definitions and assumptions

    Let $\Gamma$ be a finite additive abelian group and let $S\subseteq\Gamma$ satisfy $S=-S$ and $0\notin S$. An induced embedding is an injection $\lambda\colon V(H)\to\Gamma$ such that, for every pair of distinct vertices $u,v$, $u\sim_H v$ if and only if $\lambda(u)-\lambda(v)\in S$. The host order is $|\Gamma|$, and $\eta(H)$ is the least possible host order. The exclusion is over all such groups with $24\leq|\Gamma|<36$ and all their connection sets.
