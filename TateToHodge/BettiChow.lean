import TateToHodge.CycleRealization

/-! # The rational Betti cycle map in the statement of Theorem 1.1

The submodule R of rational equivalences may be replaced here by any
submodule killed by the cycle class. In particular the result is independent
of the construction of Chow groups used for the complex variety.
-/
noncomputable section
namespace TateToHodge.Geometry.Theory
open TensorProduct
variable {p : ℕ} (t : Theory p) (X : Variety ℂ) (R : Submodule ℤ (X.Cycle p))
    (hR : R ≤ LinearMap.ker (t.cl X))

def bettiIntegral : X.Cycle p →ₗ[ℤ] t.hodge X :=
  (t.cl X).codRestrict ((t.hodge X).restrictScalars ℤ) (t.algebraic_hodge X)

def bettiQuotient (hR : R ≤ LinearMap.ker (t.cl X)) :
    X.Cycle p ⧸ R →ₗ[ℤ] t.hodge X :=
  quotientMap R (t.bettiIntegral X)
    (fun _ hz => Subtype.ext (LinearMap.mem_ker.mp (hR hz)))

def bettiCycle (hR : R ≤ LinearMap.ker (t.cl X)) :
    (ℚ ⊗[ℤ] (X.Cycle p ⧸ R)) →ₗ[ℚ] t.hodge X :=
  (t.bettiQuotient X R hR).liftBaseChange ℚ

theorem bettiCycle_mk (a : ℚ) (z : X.Cycle p) :
    (t.bettiCycle X R hR (a ⊗ₜ[ℤ] R.mkQ z)).val = a • t.cl X z := by
  rw [bettiCycle,LinearMap.liftBaseChange_tmul]
  rfl

theorem range_bettiCycle :
    (LinearMap.range (t.bettiCycle X R hR)).map (t.hodge X).subtype =
      Submodule.span ℚ (Set.range (t.cl X)) := by
  rw [bettiCycle,LinearMap.range_liftBaseChange,Submodule.map_span]
  apply congrArg (Submodule.span ℚ)
  ext v
  constructor
  · rintro ⟨_,⟨z,rfl⟩,rfl⟩
    obtain ⟨x,rfl⟩ := R.mkQ_surjective z
    exact ⟨x,rfl⟩
  · rintro ⟨z,rfl⟩
    exact ⟨_,⟨R.mkQ z,rfl⟩,rfl⟩

theorem betti_surjective_iff :
    Function.Surjective (t.bettiCycle X R hR) ↔
      ∀ v ∈ t.hodge X, v ∈ Submodule.span ℚ (Set.range (t.cl X)) := by
  rw [← t.range_bettiCycle X R hR,← LinearMap.range_eq_top]
  constructor
  · intro h v hv
    rw [h,Submodule.map_subtype_top]
    exact hv
  · intro h
    apply top_unique
    intro v _
    obtain ⟨x,hx,he⟩ := h v v.property
    exact (show x = v from Subtype.ext he) ▸ hx

end TateToHodge.Geometry.Theory
