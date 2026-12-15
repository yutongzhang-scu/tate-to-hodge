import TateToHodge.MatrixPeriods
import TateToHodge.Transverse
import Mathlib.Data.Complex.Cardinality
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.Algebra.MvPolynomial.Cardinal

/-! # The auxiliary comparison point of Section 3

The base coordinates are augmented by all matrix entries and the
inverse determinant. A constant system also gets an independent
coordinate so that the approximation theorem has a transcendental
coordinate even if all comparison entries are algebraic.
-/
noncomputable section
namespace TateToHodge.GenericFrame
open MatrixPeriods PeriodField MvPolynomial Cardinal
open scoped IntermediateField.algebraAdjoinAdjoin

theorem ground_card : #(↥kbar) ≤ ℵ₀ := by
  letI : Algebra.IsAlgebraic ℚ kbar := by
    change Algebra.IsAlgebraic ℚ (algebraicClosure ℚ ℂ)
    infer_instance
  exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ kbar).trans
    (max_le mk_le_aleph0 le_rfl)

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 900000 in
theorem auxiliary {ι : Type} [Finite ι] (x : ι → ℂ) :
    ∃ u : ℂ, Transcendental (periodField x) u := by
  let A := Algebra.adjoin kbar (Set.range x)
  have ha : #A ≤ ℵ₀ := by
    rw [← (evaluationEquiv x).toEquiv.cardinal_eq]
    apply (mk_le_of_surjective
      (Ideal.Quotient.mk_surjective (I := relations x))).trans
    exact MvPolynomial.cardinalMk_le_max.trans
      (max_le (max_le ground_card (lt_aleph0_of_finite ι).le) le_rfl)
  have he : #(↥(periodField x)) ≤ ℵ₀ := by
    unfold periodField
    exact (Algebra.IsAlgebraic.cardinalMk_le_max (Algebra.adjoin kbar (Set.range x))
      (IntermediateField.adjoin kbar (Set.range x))).trans (max_le ha le_rfl)
  by_contra hn
  letI : Algebra.IsAlgebraic (periodField x) ℂ :=
    ⟨fun u => by_contra fun h => hn ⟨u,h⟩⟩
  have hu := (Algebra.IsAlgebraic.cardinalMk_le_max (periodField x) ℂ).trans
    (max_le he le_rfl)
  exact not_countable_complex (le_aleph0_iff_set_countable.mp
    (by rw [mk_univ]; exact hu))

variable {n : ℕ} {ι : Type} (y : ι → ℂ) (C : GroupOf n)
abbrev Idx (ι : Type) (n : ℕ) := ι ⊕ Option (Fin (n*n))

def point : Idx ι n → ℂ
  | .inl i => y i
  | .inr none => (evaluation (entries C) (determinant n))⁻¹
  | .inr (some i) => entries C i

def matrixIndices (n : ℕ) : Fin (n*n) → Idx ι n := fun j => Sum.inr (some j)

def graphEquation (ι : Type) (n : ℕ) : Poly (Idx ι n) :=
  X (.inr none) * rename (matrixIndices n) (determinant n) - 1

theorem graph_eval (z : Idx ι n → ℂ) :
    evaluation z (graphEquation ι n) =
      z (.inr none) * evaluation (z ∘ matrixIndices n) (determinant n) - 1 := by
  rw [graphEquation,map_sub,map_mul,map_one,aeval_X,aeval_rename]

theorem belongs : graphEquation ι n ∈ relations (point y C) := by
  apply RingHom.mem_ker.mpr
  rw [graph_eval]
  exact sub_eq_zero.mpr (inv_mul_cancel₀ (det_ne C))

theorem invertible (z : locus (point y C)) :
    ∃ g : GroupOf n, entries g = z.val ∘ matrixIndices n := by
  have h := z.property _ (belongs y C)
  rw [graph_eval,sub_eq_zero] at h
  exact MatrixPeriods.realize _ (right_ne_zero_of_mul_eq_one h)

def σ (z : locus (point y C)) : GroupOf n := (invertible y C z).choose

theorem σ_at : σ y C ⟨point y C,genericPoint _⟩ = C :=
  MatrixPeriods.injective (invertible y C _).choose_spec

theorem projection (z : locus (point y C)) : z.val ∘ Sum.inl ∈ locus y := by
  intro f hf
  have hv : rename Sum.inl f ∈ relations (point y C) := by
    apply RingHom.mem_ker.mpr
    rw [aeval_rename]
    exact RingHom.mem_ker.mp hf
  rw [← aeval_rename]
  exact z.property _ hv

theorem constant_coordinate (C : GroupOf n) :
    ∃ u : ℂ, Transcendental (periodField (entries C)) u ∧
      Transcendental kbar (point (fun _ : Unit => u) C (.inl ())) := by
  obtain ⟨u,hu⟩ := auxiliary (entries C)
  refine ⟨u,hu,?_⟩
  exact hu.restrictScalars (algebraMap (↥kbar) (periodField (entries C))).injective

variable {V U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

theorem active (e : V →ₗ[ℂ] ℂ) (D : GroupOf n → V ≃ₗ[ℂ] U) :
    (step ((LinearMap.ker e).map (D (σ y C ⟨point y C,genericPoint _⟩)).toLinearMap) 1).comap
      (D C).toLinearMap = LinearMap.ker e := by
  rw [σ_at,show ∀ P : Submodule ℂ U, step P 1 = P by intro P; simp [step]]
  exact Submodule.comap_map_eq_of_injective (D C).injective _

end TateToHodge.GenericFrame
