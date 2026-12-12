# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    First strict dimension for the complex Grothendieck constant

## Original statement

    Determine the least positive integer $d$ for which the finite-dimensional complex Grothendieck constant $K_d$ exceeds one. Show that the minimum is $3$ by exhibiting a matrix in dimension three and ruling out every smaller positive dimension. In the Schur multiplier formulation the two required conclusions are
    
    $$
    \mathcal S_3\setminus\operatorname{conv}(\mathcal D_3)\ne\varnothing,
    \qquad
    \mathcal S_d\subseteq\operatorname{conv}(\mathcal D_d)
    \quad\text{for every integer }1\le d<3.
    $$

## Source or original work

    Nengkun Yu, Runyao Duan, and Quanhua Xu, in the first preprint version of their paper on distances from unital quantum channels to mixtures of unitary channels. Section Seven, page twelve, last paragraph before the acknowledgements.

## Definitions and assumptions

    For each positive integer $d$, let $M_d(\mathbb C)$ be the complex square matrices and define $\Phi_S(X)=S\circ X$, where $\circ$ is entrywise multiplication. The induced trace norm is $\|\Phi_S\|_{1\to 1}=\sup_{\|X\|_1\le 1}\|\Phi_S(X)\|_1$, where $\|X\|_1$ is the sum of the singular values of $X$. Use the following sets and constant.
    
    $$
    \begin{aligned}
    \mathcal S_d &= \{S\in M_d(\mathbb C):\|\Phi_S\|_{1\to 1}\le 1\},\\
    \mathcal D_d &= \{(\overline{\alpha_i}\beta_j)_{i,j=1}^d:
     \alpha,\beta\in\mathbb C^d,\ |\alpha_i|\le 1,\ |\beta_j|\le 1
     \text{ for all } i,j\},\\
    K_d &= \min\{K\ge 0:\mathcal S_d\subseteq K\operatorname{conv}(\mathcal D_d)\}.
    \end{aligned}
    $$
    
    The convex hull uses finite convex combinations with real weights. Equivalently, $S\in\mathcal S_d$ exactly when $S_{ij}=\langle x_i,y_j\rangle$ for all $i,j$, with $x_i$ and $y_j$ in the unit ball of a common finite-dimensional complex Hilbert space. The inner product is conjugate-linear in its first argument. The Lean target uses this factorization and the finite convex combination definition.
