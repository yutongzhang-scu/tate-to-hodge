import TateToHodge.WeightZero
import Mathlib.Topology.LocallyConstant.Basic

/-! # Fixed-part transport in a Betti chart

The fixed part is a constant Hodge structure with its own decomposition.
Its whole inclusion into the pullback variation is a flat morphism of
Hodge structures. We deduce the equality of the components of a
particular row up to the first exit, in the original Betti marking.
-/
noncomputable section
namespace TateToHodge.WeightZero
open Module Set

variable {X Z U L : Type} [TopologicalSpace X] [TopologicalSpace Z]
    [AddCommGroup U] [Module ℂ U]
    {e : Dual ℂ U} (d : Mark X U e) (b : Z → X) (z : Z) (hz : b z ∈ d.chart)
    (Γ : Type) [Group Γ] [MulAction Γ L] (betti : L → Dual ℂ U)

/-- The image of the constant subvariation at a basepoint is the full
space of monodromy invariants. The local coordinates of flat sections
are locally constant on the preimage of a marking chart. -/
structure FixedPart where
  I : Type
  [add : AddCommGroup I]
  [mod : Module ℂ I]
  project : Fin d.n → I →ₗ[ℂ] I
  inc : ↥(b ⁻¹' d.chart) → I →ₗ[ℂ] Dual ℂ U
  image : ∀ r, betti r ∈ LinearMap.range (inc ⟨z,hz⟩) ↔ ∀ g : Γ, g • r = r
  flat : ∀ w : I, IsLocallyConstant (fun s => inc s w)
  hodge : ∀ s w j, inc s (project j w) = (inc s w).comp (d.proj j (b s.val))

attribute [instance] FixedPart.add FixedPart.mod

namespace FixedPart
variable {d b z hz Γ betti} (f : FixedPart d b z hz Γ betti)

theorem along (x : Z) (γ : Path z x) (t : unitInterval)
    (inside : ∀ u ≤ t, b (γ u) ∈ d.chart) (w : f.I) :
    f.inc ⟨γ t,inside t le_rfl⟩ w = f.inc ⟨z,hz⟩ w := by
  have h (u : unitInterval) : t*u ≤ t := by
    change t.val*u.val ≤ t.val
    exact mul_le_of_le_one_right t.property.1 u.property.2
  let l : unitInterval → ↥(b ⁻¹' d.chart) :=
    fun u => ⟨γ (t*u),inside _ (h u)⟩
  have hcont : Continuous (fun u : unitInterval => t*u) :=
    (show Continuous (fun u : unitInterval => (t.val:ℝ) * u.val) from
      continuous_const.mul continuous_subtype_val).subtype_mk _
  have hl : Continuous l := (γ.continuous.comp hcont).subtype_mk _
  have h₀ : l 0 = ⟨z,hz⟩ := Subtype.ext (by simp [l,γ.source])
  have h₁ : l 1 = ⟨γ t,inside t le_rfl⟩ := Subtype.ext (by simp [l])
  have he := ((f.flat w).comp_continuous hl).apply_eq_of_preconnectedSpace 1 0
  simpa only [Function.comp_apply,h₀,h₁] using he

include f in
theorem components (r : L) (hr : betti r = e) (hm : ∀ g : Γ, g • r = r)
    (x : Z) (γ : Path z x) (t : unitInterval)
    (inside : ∀ u ≤ t, b (γ u) ∈ d.chart) (j : Fin d.n) :
    e.comp (d.proj j (b (γ t))) = e.comp (d.proj j (b z)) := by
  obtain ⟨w,hw⟩ := (f.image r).mpr hm
  have h := f.along x γ t inside (f.project j w)
  rw [f.hodge,f.hodge,f.along x γ t inside w,hw,hr] at h
  exact h

end FixedPart
end TateToHodge.WeightZero
