import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.GroupTheory.Index
import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-! # Orbit-stabilizer and descent along a surjection

The geometric stabilizer has finite index. For the arithmetic action
we use the actual finite intermediate field of the chosen component.
-/

namespace TateToHodge.Monodromy

open MulAction

section Orbit
variable {G V : Type*} [Group G] [MulAction G V] (v : V)

/-- Orbit-stabilizer, expressed without choosing an enumeration of the orbit. -/
theorem finite_orbit_iff_finite_index :
    (orbit G v).Finite ↔ (stabilizer G v).FiniteIndex := by
  constructor
  · intro hf
    letI : Finite (orbit G v) := hf.to_subtype
    letI : Finite (G ⧸ stabilizer G v) :=
      Finite.of_surjective _ (orbitEquivQuotientStabilizer G v).surjective
    exact Subgroup.finiteIndex_of_finite_quotient
  · intro h
    letI := h
    exact Set.finite_coe_iff.mp
      (Finite.of_surjective _ (orbitEquivQuotientStabilizer G v).symm.surjective)

end Orbit

section Galois
variable {E K V : Type*} [Field E] [Field K] [Algebra E K]
    [MulAction (K ≃ₐ[E] K) V] (v : V)

/-- Invariance over a specified finite extension of the base field. -/
def FixedOver (L : IntermediateField E K) : Prop :=
  ∀ σ : K ≃ₐ[E] K, σ ∈ L.fixingSubgroup → σ • v = v

/-- Constant-system descent along the surjection in SGA 1, Exp. IX, Thm 6.1.
The image group is identified with the subgroup fixing the given field. -/
theorem fixedOver_of_surjective {P : Type*} [Group P] (L : IntermediateField E K)
    (ρ : P →* L.fixingSubgroup) (hsurj : Function.Surjective ρ)
    (hinv : ∀ γ : P, (ρ γ : K ≃ₐ[E] K) • v = v) :
    FixedOver v L := by
  intro σ hσ
  obtain ⟨γ, hγ⟩ := hsurj ⟨σ, hσ⟩
  simpa only [hγ] using hinv γ

end Galois
end TateToHodge.Monodromy
