# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Zhou’s conjecture on the sharp degree-six threshold for strong Y–Δ moves

## Original statement

    For a finite simple undirected graph $G$, let $F(G)$ be the family of finite graphs reachable from $G$ by a finite sequence of $\Delta$–Y and Y–$\Delta$ moves. Let $F_{\mathrm{str}}(G)$ be the family reachable by a finite sequence of $\Delta$–Y and strong Y–$\Delta$ moves. The empty sequence is allowed in both families, and reachable graphs are considered up to graph isomorphism.
    
    A $\Delta$–Y move deletes the three edges of a triangle and adds a new vertex adjacent to exactly its three vertices. A Y–$\Delta$ move deletes a vertex of degree three and inserts the missing edges among its three former neighbors so that they form a triangle. This reverse move is strong if those three neighbors are pairwise nonadjacent before the move.
    
    For $d\in\mathbb{N}$, let $P(d)$ assert that $F(G)=F_{\mathrm{str}}(G)$ for every such starting graph $G$ in which each vertex has degree at least $d$. The conjecture that six is the least threshold takes the form
    $$
    P(6)\ \land\ \bigl(\forall d\in\mathbb{N},\ d<6\ \Rightarrow\ \neg P(d)\bigr).
    $$

## Source or original work

    Zhichen Zhou, “Δ-Y Moves and Partial Steiner Systems,” arXiv:2609.08963v1, 8 September 2026. §2, p. 4, the unnumbered conjecture immediately after Lemma 10. Definitions 3–5 on p. 3 specify the moves and reachable families.

## Definitions and assumptions

    The degree bound applies to the starting graph. The starting graph may be disconnected.
