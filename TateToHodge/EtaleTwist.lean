import TateToHodge.EtaleSite
import TateToHodge.GeometricAction
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # The Galois action on twisted dyadic étale cohomology

After taking the inverse limit of the finite coefficient groups,
we extend scalars to the field of 2-adic numbers. In the trivialization
of the Tate line the twist is multiplication by the p-th power of
the cyclotomic character.
-/
noncomputable section
namespace TateToHodge.Etale
open AlgebraicGeometry CategoryTheory Geometry Opposite TensorProduct

abbrev HZ (X : Scheme.{0}) (j : ℕ) := ↥(integral ((cohomology j).obj (op X)))
abbrev HQ (X : Scheme.{0}) (j : ℕ) := ℚ_[2] ⊗[ℤ_[2]] HZ X j

def pull {X Y : Scheme.{0}} (j : ℕ) (f : X ⟶ Y) : HQ Y j →ₗ[ℚ_[2]] HQ X j :=
  (mapIntegral ((cohomology j).map f.op)).baseChange ℚ_[2]

theorem pull_id (j : ℕ) (X : Scheme.{0}) : pull j (𝟙 X) = LinearMap.id := by
  unfold pull
  rw [op_id,(cohomology j).map_id]
  have h : mapIntegral (𝟙 ((cohomology j).obj (op X))) = LinearMap.id :=
    LinearMap.ext mapIntegral_id
  rw [h,LinearMap.baseChange_id]

theorem pull_comp {X Y Z : Scheme.{0}} (j : ℕ) (f : X ⟶ Y) (g : Y ⟶ Z) :
    pull j (f ≫ g) = (pull j f).comp (pull j g) := by
  unfold pull
  rw [op_comp,(cohomology j).map_comp,← LinearMap.baseChange_comp]
  rfl

variable {K : Type} [Field K] [Algebra K Ω] (Y : Variety K) (p : ℕ)

abbrev H := HQ (fiber Y) (2*p)

def twist (σ : Ω ≃ₐ[K] Ω) : H Y p →ₗ[ℚ_[2]] H Y p :=
  (character K σ ^ p) • pull (2*p) (deck Y σ)

theorem twist_one : twist Y p 1 = LinearMap.id := by
  rw [twist,deck_one,pull_id,map_one,one_pow,one_smul]

theorem twist_mul (σ τ : Ω ≃ₐ[K] Ω) :
    twist Y p (σ * τ) = (twist Y p σ).comp (twist Y p τ) := by
  rw [twist,deck_mul,pull_comp,map_mul,mul_pow,twist,twist]
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply,LinearMap.smul_apply,map_smul,mul_smul]
  exact smul_comm _ _ _

def action : (Ω ≃ₐ[K] Ω) →* Module.End ℚ_[2] (H Y p) where
  toFun := twist Y p
  map_one' := twist_one Y p
  map_mul' := twist_mul Y p

def fixed : Submodule ℚ_[2] (H Y p) where
    carrier := {v | ∀ σ, action Y p σ v = v}
    zero_mem' σ := map_zero (action Y p σ)
    add_mem' hx hy σ := by rw [map_add,hx σ,hy σ]
    smul_mem' a x hx σ := by rw [map_smul,hx σ]

theorem fixed_iff (v : H Y p) : v ∈ fixed Y p ↔ ∀ σ, action Y p σ v = v := by
  exact Iff.rfl

end TateToHodge.Etale
