# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Qian–Wang’s conjecture on separable states outside the stabilizer hull

## Original statement

    Prove that there exists a separable two-qubit density matrix $\rho$ such that, for every pair of one-qubit unitaries $U_A,U_B\in\mathrm{U}(2)$,
    $$
    (U_A\otimes U_B)\rho(U_A\otimes U_B)^\dagger\notin\operatorname{STAB}_2.
    $$
    A two-qubit witness suffices to establish the existence conjectured in Appendix F for multi-qubit states.

## Source or original work

    Dongheng Qian and Jing Wang, Quantum non-local nonstabilizerness, Phys. Rev. A 111, 052443 (2025), DOI 10.1103/PhysRevA.111.052443, arXiv:2502.06393v4. Appendix F, arXiv PDF p. 8.

## Definitions and assumptions

    A density matrix is positive semidefinite and has trace one. Separability means membership in the real convex hull of the projectors onto normalized product vectors $a\otimes b$ with $a,b\in\mathbb{C}^2$. The set $\operatorname{STAB}_2$ is the real convex hull of the projectors onto all pure two-qubit stabilizer vectors. Such a vector is a unit vector in the common $+1$ eigenspace of two commuting signed Pauli products. Each product is of the form $\pm(P_A\otimes P_B)$ with $P_A,P_B\in\{I,X,Y,Z\}$. Neither generator equals $\pm I_4$, and the generators are distinct up to sign. A single pair of local unitaries acts on the whole density matrix.
