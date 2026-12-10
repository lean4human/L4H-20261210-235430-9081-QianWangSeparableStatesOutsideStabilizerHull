import Mathlib

open Matrix
open scoped ComplexOrder Kronecker

inductive QianWangStabilizer.Pauli
  | I | X | Y | Z

def QianWangStabilizer.qubitX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

def QianWangStabilizer.qubitZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

noncomputable def QianWangStabilizer.pauliMatrix :
    QianWangStabilizer.Pauli → Matrix (Fin 2) (Fin 2) ℂ
  | .I => 1
  | .X => QianWangStabilizer.qubitX
  | .Y => Complex.I • (QianWangStabilizer.qubitX * QianWangStabilizer.qubitZ)
  | .Z => QianWangStabilizer.qubitZ

abbrev QianWangStabilizer.Index := Fin 2 × Fin 2

def QianWangStabilizer.unitVector {n : Type*} [Fintype n] (x : n → ℂ) : Prop :=
  star x ⬝ᵥ x = 1

def QianWangStabilizer.isHermitianPauli
    (P : Matrix QianWangStabilizer.Index QianWangStabilizer.Index ℂ) : Prop :=
  ∃ a b : QianWangStabilizer.Pauli,
    P = QianWangStabilizer.pauliMatrix a ⊗ₖ QianWangStabilizer.pauliMatrix b ∨
    P = -(QianWangStabilizer.pauliMatrix a ⊗ₖ QianWangStabilizer.pauliMatrix b)

def QianWangStabilizer.pureStabilizer (ψ : QianWangStabilizer.Index → ℂ) : Prop :=
  QianWangStabilizer.unitVector ψ ∧
    ∃ P Q : Matrix QianWangStabilizer.Index QianWangStabilizer.Index ℂ,
      QianWangStabilizer.isHermitianPauli P ∧ QianWangStabilizer.isHermitianPauli Q ∧
        P ≠ 1 ∧ P ≠ -1 ∧ Q ≠ 1 ∧ Q ≠ -1 ∧ Q ≠ P ∧ Q ≠ -P ∧
        P * Q = Q * P ∧ P *ᵥ ψ = ψ ∧ Q *ᵥ ψ = ψ

def QianWangStabilizer.stabilizerHull :
    Set (Matrix QianWangStabilizer.Index QianWangStabilizer.Index ℂ) :=
  convexHull ℝ {A | ∃ ψ : QianWangStabilizer.Index → ℂ,
    QianWangStabilizer.pureStabilizer ψ ∧ A = Matrix.vecMulVec ψ (star ψ)}

def QianWangStabilizer.productPureProjectors :
    Set (Matrix QianWangStabilizer.Index QianWangStabilizer.Index ℂ) :=
  {A | ∃ a b : Fin 2 → ℂ, QianWangStabilizer.unitVector a ∧ QianWangStabilizer.unitVector b ∧
    let v : QianWangStabilizer.Index → ℂ := fun i => a i.1 * b i.2
    A = Matrix.vecMulVec v (star v)}

def wishpool_target_prop : Prop :=
  ∃ ρ : Matrix QianWangStabilizer.Index QianWangStabilizer.Index ℂ,
    (ρ.PosSemidef ∧ ρ.trace = 1) ∧
      ρ ∈ convexHull ℝ QianWangStabilizer.productPureProjectors ∧
      ∀ UA UB : Matrix.unitaryGroup (Fin 2) ℂ,
        let U := (UA : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (UB : Matrix (Fin 2) (Fin 2) ℂ)
        U * ρ * star U ∉ QianWangStabilizer.stabilizerHull
