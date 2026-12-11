-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Quantum.Information.SeparableStateLocalUnitaryStabilizerObstruction

open Matrix
open scoped ComplexOrder Kronecker
open D5.S3.Quantum.Information.StabilizerPairLocalUnitaryInequivalence (Pauli pauliMatrix)
open D5.S3.Quantum.Information.SeparableStateLocalUnitaryStabilizerObstruction
open D5.S3.Quantum.PureState.PureStateHandshake (rankOneDensity)
open D5.S3.Quantum.Recovery.FiniteLocalLatitudeGeometry (productVector)
open D5.S3.Quantum.Decoherence.ProjectedUnistochasticDynamics (unitaryEvolution)

private def qianWangToUpstreamPauli : QianWangStabilizer.Pauli → Pauli
  | .I => .I
  | .X => .X
  | .Y => .Y
  | .Z => .Z

private def qianWangFromUpstreamPauli : Pauli → QianWangStabilizer.Pauli
  | .I => .I
  | .X => .X
  | .Y => .Y
  | .Z => .Z

private theorem qianWangToUpstreamPauli_matrix (a : QianWangStabilizer.Pauli) :
    QianWangStabilizer.pauliMatrix a = pauliMatrix (qianWangToUpstreamPauli a) := by
  cases a <;> rfl

private theorem qianWangFromUpstreamPauli_matrix (a : Pauli) :
    QianWangStabilizer.pauliMatrix (qianWangFromUpstreamPauli a) = pauliMatrix a := by
  cases a <;> rfl

private theorem qianWangHermitianPauli_iff
    (P : Matrix QianWangStabilizer.Index QianWangStabilizer.Index ℂ) :
    QianWangStabilizer.isHermitianPauli P ↔ IsHermitianPauli P := by
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨qianWangToUpstreamPauli a, qianWangToUpstreamPauli b, ?_⟩
    simpa only [qianWangToUpstreamPauli_matrix] using h
  · rintro ⟨a, b, h⟩
    refine ⟨qianWangFromUpstreamPauli a, qianWangFromUpstreamPauli b, ?_⟩
    simpa only [qianWangFromUpstreamPauli_matrix] using h

private theorem qianWangPureStabilizer_iff (ψ : QianWangStabilizer.Index → ℂ) :
    QianWangStabilizer.pureStabilizer ψ ↔ PureStabilizer ψ := by
  simp only [QianWangStabilizer.pureStabilizer, PureStabilizer,
    QianWangStabilizer.unitVector, unitVector, qianWangHermitianPauli_iff]

private theorem qianWangStabilizerHull_eq : QianWangStabilizer.stabilizerHull = STAB := by
  simp only [QianWangStabilizer.stabilizerHull, STAB, qianWangPureStabilizer_iff, rankOneDensity]

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨ρ, hdensity, hsep, havoids⟩ :=
    D5.S3.Quantum.Information.SeparableStateLocalUnitaryStabilizerObstruction.result
  have hsep' : ρ ∈ convexHull ℝ QianWangStabilizer.productPureProjectors := by
    simpa only [Separable, ProductPureProjectors, QianWangStabilizer.productPureProjectors,
      QianWangStabilizer.unitVector, unitVector, rankOneDensity, productVector] using hsep
  refine ⟨ρ, hdensity, hsep', ?_⟩
  intro UA UB
  simpa only [localAction, localMatrix, unitaryEvolution, qianWangStabilizerHull_eq] using
    havoids UA UB
