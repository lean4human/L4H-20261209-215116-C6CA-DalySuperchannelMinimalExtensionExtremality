# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Daly’s Remark 4.1 on extreme points among minimum-rank superchannel extensions

## Original statement

    Let $d_1,r_1,d_2,r_2$ be positive integers and write $M_d$ for the complex $d\times d$ matrices. Let $\Gamma$ be a quantum superchannel (QSC) from $\operatorname{SCPTP}(d_1,r_1)$ to $\operatorname{SCPTP}(d_2,r_2)$ in the sense of Definition 3.4. Here $\operatorname{SCPTP}(d,r)$ is the complex linear span of the completely positive trace-preserving maps $M_d\to M_r$.
    
    Let $\mathcal E(\Gamma)$ be the set of quantum superchannels $S\colon L(M_{d_1},M_{r_1})\to L(M_{d_2},M_{r_2})$ in the sense of Remark 3.7 whose restriction to the input channel span equals $\Gamma$. For a linear map $L$ on matrix algebras, let $C_L=(L(E_{ij}))_{i,j}$ denote its input-first Choi matrix, where $E_{ij}$ are the input matrix units. Let $R_i$ be the corresponding Choi isomorphism on $L(M_{d_i},M_{r_i})$, and put $\widetilde S=R_2\circ S\circ R_1^{-1}$. For each $S\in\mathcal E(\Gamma)$ define
    $$e(S)=\operatorname{rank}\!\left(\operatorname{Tr}_{r_1}\operatorname{Tr}_{r_2} C_{\widetilde S}\right),$$
    where the partial traces remove the two output factors of dimensions $r_1$ and $r_2$.
    
    If $S\in\mathcal E(\Gamma)$ satisfies $e(S)\le e(G)$ for every $G\in\mathcal E(\Gamma)$, must $S$ be an extreme point of $\mathcal E(\Gamma)$ for real convex combinations?

## Source or original work

    Pádraig C. Daly, Axiomatic Approach to Quantum Superchannels, arXiv:2210.00370v1, 1 October 2022. DOI 10.48550/arXiv.2210.00370. Section 4, Remark 4.1, p. 11.

## Definitions and assumptions

    All matrix algebras are finite-dimensional. The complex-linear map $\Gamma$ preserves completely positive trace-preserving maps. For every auxiliary channel span, $\Gamma$ tensored with its identity sends completely positive maps in the input tensor space to completely positive maps in the output tensor space. A full-space extension $S$ sends completely positive maps to completely positive maps, does so after tensoring with the identity on any full auxiliary map space, and sends trace-preserving maps to trace-preserving maps.
