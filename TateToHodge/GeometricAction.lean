import TateToHodge.SmoothProjective
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter

/-! # The action of an arithmetic automorphism on a geometric fiber

Spec is contravariant. The two pullbacks, first along Spec and later
along cohomology, make the resulting action a left action.
-/
noncomputable section
namespace TateToHodge.Etale
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Geometry

variable {K : Type} [Field K] [Algebra K Ω] (Y : Variety K)

abbrev fiber := (Y.baseChange (algebraMap K Ω)).scheme

def deck (σ : Ω ≃ₐ[K] Ω) : fiber Y ⟶ fiber Y :=
  pullback.lift (pullback.fst Y.π (spec (algebraMap K Ω)))
    (pullback.snd Y.π (spec (algebraMap K Ω)) ≫ spec σ.toRingEquiv.toRingHom) (by
      rw [pullback.condition,Category.assoc,spec_comp]
      have h : σ.toRingEquiv.toRingHom.comp (algebraMap K Ω) = algebraMap K Ω :=
        RingHom.ext σ.commutes
      rw [h])

theorem deck_fst (σ : Ω ≃ₐ[K] Ω) :
    deck Y σ ≫ pullback.fst Y.π (spec (algebraMap K Ω)) =
      pullback.fst Y.π (spec (algebraMap K Ω)) :=
  pullback.lift_fst _ _ _

theorem deck_snd (σ : Ω ≃ₐ[K] Ω) :
    deck Y σ ≫ pullback.snd Y.π (spec (algebraMap K Ω)) =
      pullback.snd Y.π (spec (algebraMap K Ω)) ≫ spec σ.toRingEquiv.toRingHom :=
  pullback.lift_snd _ _ _

theorem deck_one : deck Y 1 = 𝟙 (fiber Y) := by
  apply pullback.hom_ext
  · rw [deck_fst,Category.id_comp]
  · rw [deck_snd,Category.id_comp]
    have h : spec (1 : Ω ≃ₐ[K] Ω).toRingEquiv.toRingHom = 𝟙 (base Ω) := Spec.map_id _
    rw [h,Category.comp_id]

theorem deck_mul (σ τ : Ω ≃ₐ[K] Ω) :
    deck Y (σ*τ) = deck Y σ ≫ deck Y τ := by
  apply pullback.hom_ext
  · rw [Category.assoc,deck_fst,deck_fst,deck_fst]
  · rw [Category.assoc,deck_snd,deck_snd,← Category.assoc,deck_snd,Category.assoc]
    exact congrArg (fun f => pullback.snd Y.π (spec (algebraMap K Ω)) ≫ f)
      (spec_comp τ.toRingEquiv.toRingHom σ.toRingEquiv.toRingHom).symm

/-- The 2-adic character used for the Tate twist. -/
def character (K : Type) [Field K] [Algebra K Ω] : (Ω ≃ₐ[K] Ω) →* ℚ_[2] :=
  ((algebraMap ℤ_[2] ℚ_[2]).toMonoidHom.comp (Units.coeHom _ : ℤ_[2]ˣ →* ℤ_[2])).comp
    ((CyclotomicCharacter Ω 2).comp (MulSemiringAction.toRingAut (Ω ≃ₐ[K] Ω) Ω))

end TateToHodge.Etale
