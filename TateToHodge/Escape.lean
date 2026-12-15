import TateToHodge.Isolation
import Mathlib.Analysis.Complex.Basic

/-! # Escape from an affine coordinate neighborhood (Section 3)
The one-dimensional constructible image theorem is used in the
form that an infinite constructible subset of the affine line is cofinite.
-/
namespace TateToHodge.Escape
open Set

theorem unbounded (S : Set ℂ) (hs : Sᶜ.Finite) (R : ℝ) :
    ∃ z ∈ S, R < ‖z‖ := by
  obtain ⟨b,hb⟩ := (hs.image (fun z : ℂ => ‖z‖)).bddAbove
  let x := max 0 (max R b) + 1
  have hx : 0 < x := by unfold x; linarith [le_max_left (0:ℝ) (max R b)]
  have hz : ‖(x:ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_eq_abs,abs_of_pos hx]
  have hx' : max R b < x := by unfold x; linarith [le_max_right (0:ℝ) (max R b)]
  refine ⟨x,?_,by rw [hz]; exact lt_of_le_of_lt (le_max_left _ _) hx'⟩
  by_contra h
  have ht := hb (mem_image_of_mem (fun z : ℂ => ‖z‖) (show (x:ℂ) ∈ Sᶜ from h))
  change ‖(x:ℂ)‖ ≤ b at ht
  rw [hz] at ht
  exact (not_le_of_gt ((le_max_right _ _).trans_lt hx')) ht

variable {X : Type*} [TopologicalSpace X] {U : Set X}

/-- 'coord' can be extended arbitrarily outside the affine chart. The
constructible-image condition is needed only under the supposition that
the whole component stays inside the neighborhood. -/
structure Component (X : Type*) [TopologicalSpace X] (U : Set X) (p : X) where
  Z : Type
  [top : TopologicalSpace Z]
  [connected : PathConnectedSpace Z]
  map : Z → X
  continuous : Continuous map
  start : Z
  sheet : map start = p
  coord : X → ℂ
  regular : ContinuousOn coord (closure U)
  infinite : Set.range map ⊆ U → (Set.range (coord ∘ map)).Infinite
  constructible : Set.range map ⊆ U → (Set.range (coord ∘ map)).Finite ∨
    (Set.range (coord ∘ map))ᶜ.Finite

variable {p : X}

theorem leaves (c : Component X U p) (hc : IsCompact (closure U)) :
    ∃ z, c.map z ∉ U := by
  by_contra! h
  have hs : Set.range c.map ⊆ U := by rintro _ ⟨z,rfl⟩; exact h z
  have hf := (c.constructible hs).resolve_left (c.infinite hs)
  obtain ⟨b,hb⟩ := hc.bddAbove_image c.regular.norm
  obtain ⟨_,⟨z,rfl⟩,hz⟩ := unbounded _ hf b
  exact (not_le_of_gt hz) (hb (mem_image_of_mem _ (subset_closure (h z))))

attribute [instance] Component.top Component.connected

def projected (c : Component X U p) {z : c.Z} (γ : Path c.start z) :
    Path p (c.map z) := (γ.map c.continuous).cast c.sheet.symm rfl

theorem escapes (c : Component X U p) (hc : IsCompact (closure U))
    (d : ↥(closure U) → ℝ) (hp : p ∈ U)
    (fixed : ∀ z (γ : Path c.start z),
      Isolation.ConstantUntilExit U d p hp (projected c γ)) :
    Isolation.Escapes U d p hp := by
  obtain ⟨z,hz⟩ := leaves c hc
  obtain ⟨γ⟩ := PathConnectedSpace.joined c.start z
  exact ⟨_,hz,projected c γ,fixed z γ⟩

end TateToHodge.Escape
