# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Shrinkable subsets of generalized affine convex geometries

## Original statement

    Equip $P$ with the convex geometry whose closed sets are the subsets $A\subseteq P$ satisfying $P\cap\operatorname{conv}_{\mathbb R}(A\cup Q)=A$. Characterize the shrinkable subsets of this geometry in terms of $P$ and $Q$. A subset is shrinkable if it is a fiber of size at least two in some resolution of this geometry whose base has at least two elements. Thus a shrinkable subset must satisfy $1<|S|<|P|$.
    
    Prove the following geometric criterion for every $S$ in that size range. For each $r\in P$, a minimal support for $r$ means a set $C\subseteq P\setminus\{r\}$ that is inclusion-minimal subject to $r\in\operatorname{conv}_{\mathbb R}(C\cup Q)$. Then $S$ is shrinkable if and only if all pairs $(r,C)$ with $C$ a minimal support for $r$ satisfy both requirements:
    
    1. If $r\in S$, either $C\subseteq S$, or $C\cap S=\varnothing$ and $S\subseteq\operatorname{conv}_{\mathbb R}(C\cup Q)$.
    2. If $r\notin S$ and $C\cap S\ne\varnothing$, then $C\cap S=\{s\}$ for some $s$, and for every $t\in S$,
       $$r\in\operatorname{conv}_{\mathbb R}\bigl((C\setminus\{s\})\cup\{t\}\cup Q\bigr).$$
    
    The Lean target encodes shrinkability using the equivalent closed-set removal and replacement conditions of Theorem 3.8 in the source.

## Source or original work

    Domenico Cantone, Jean-Paul Doignon, Alfio Giarlotta and Stephen Watson, Resolutions of Convex Geometries, arXiv version one, dated March 2, 2021. Section Six, Future Work and Open Problems, the first question in item Seven, printed page Twenty-Eight.

## Definitions and assumptions

    Let $d$ be a nonnegative integer. Let $P,Q\subseteq\mathbb R^d$ be finite, with $P\ne\varnothing$ and $P\cap\operatorname{conv}_{\mathbb R}(Q)=\varnothing$. The auxiliary set $Q$ may be empty. Let $S\subseteq P$ be arbitrary.
