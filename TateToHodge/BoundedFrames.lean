import TateToHodge.MovingTransport
import TateToHodge.FlagBasis

/-! # The frame condition for the quotient residue rule in weight zero

A fixed ambient basis and a change of basis bounded in both directions
give uniformly bounded matrices and inverses. We exhibit the moving
kernel and every step by subsets of the transported basis.
-/
namespace TateToHodge.MovingKernel
open Module Submodule Topology Filter FlagBasis QuotientLowerBound

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {E : ℕ → Submodule ℂ W} {p : W →L[ℂ] W} {P : Submodule ℂ W}

def BoundedFrames (E : ℕ → Submodule ℂ W) (F : ℤ → Submodule ℂ W) : Prop :=
  ∃ (s : Set W) (b : Basis s ℂ W), ∀ᶠ n in atTop, ∃ T : W ≃ₗ[ℂ] W,
    (∀ x, ‖T x‖ ≤ 2 * ‖x‖) ∧ (∀ x, ‖T.symm x‖ ≤ 2 * ‖x‖) ∧
    Exhibits (Set.range (b.map T)) (E n) ∧
    ∀ j, Exhibits (Set.range (b.map T)) (F j)

theorem frames {B H : Submodule ℂ W} (F : ℤ → Submodule ℂ W) (ha : Antitone F)
    (ht : ∀ᶠ n in atTop, Nonempty (BoundedTransport B P H (E n)))
    (hf : ∀ n (d : BoundedTransport B P H (E n)) j, (F j).map d.T.toLinearMap = F j) :
    BoundedFrames E F := by
  obtain ⟨s,b,hb,hf'⟩ := simultaneous F ha B
  refine ⟨s,b,?_⟩
  filter_upwards [ht] with n hn
  obtain ⟨d⟩ := hn
  have he : Set.range (b.map d.T) = d.T.toLinearMap '' Set.range b := by
    rw [← Set.range_comp]
    rfl
  refine ⟨d.T,d.forward,d.inverse,?_,?_⟩
  · rw [he]
    simpa only [d.move] using hb.map d.T.toLinearMap
  · intro j
    rw [he,← hf n d j]
    exact (hf' j).map _

theorem both (h : Tendsto (fun n => proj (E n)) atTop (𝓝 p)) (hc : IsCompl P (space p))
    (e : W →ₗ[ℂ] ℂ) (he : ∀ n, E n ≤ LinearMap.ker e)
    (F : ℤ → Submodule ℂ W) (ha : Antitone F) (N : ℕ) :
    BoundedFrames E (twoStep e) ∧ BoundedFrames E (Adapted.shorten F P N) := by
  have ht := transport h hc (LinearMap.ker e) (kernel h e he) he
  constructor
  · apply frames _ _ ht
    · intro n d j
      simp only [twoStep]
      split
      · rw [Submodule.map_top,d.T.range]
      split
      · exact d.preserve
      · exact Submodule.map_bot _
    · intro i j hij
      simp only [twoStep]
      split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | omega
  · apply frames _ (Adapted.shorten_anti _ _ _ ha) ht
    intro n d j
    unfold Adapted.shorten
    split
    · rw [Submodule.map_top,d.T.range]
    apply eq_of_le_of_finrank_eq
    · rintro _ ⟨x,hx,rfl⟩
      change d.T x ∈ _
      rw [d.fixed x hx.2]
      exact hx
    · rw [LinearEquiv.finrank_map_eq]

end TateToHodge.MovingKernel
