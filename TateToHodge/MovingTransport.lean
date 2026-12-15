import TateToHodge.MovingKernel

/-! # Uniform transport of a fixed pair of flags and a moving kernel

Fix a complement P of the limit B. The map which is the identity on P
and orthogonal projection onto Eₙ on B is a small perturbation of the
identity. It preserves every step contained in P as well as the
hyperplane containing all the kernels.
-/
noncomputable section
namespace TateToHodge.MovingKernel
open Module Submodule Topology Filter

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {E : ℕ → Submodule ℂ W} {p : W →L[ℂ] W} {P : Submodule ℂ W}

structure BoundedTransport (B P H U : Submodule ℂ W) where
  T : W ≃ₗ[ℂ] W
  forward : ∀ x, ‖T x‖ ≤ 2 * ‖x‖
  inverse : ∀ x, ‖T.symm x‖ ≤ 2 * ‖x‖
  fixed : ∀ x ∈ P, T x = x
  move : B.map T.toLinearMap = U
  preserve : H.map T.toLinearMap = H

theorem small_equiv (A : W →ₗ[ℂ] W) (h : ∀ x, ‖A x - x‖ ≤ 1/2 * ‖x‖) :
    ∃ T : W ≃ₗ[ℂ] W, T.toLinearMap = A ∧
      (∀ x, ‖T x‖ ≤ 2 * ‖x‖) ∧ ∀ x, ‖T.symm x‖ ≤ 2 * ‖x‖ := by
  have hu (x) : ‖A x‖ ≤ 2 * ‖x‖ := by
    have h₁ := norm_add_le (A x - x) x
    rw [sub_add_cancel] at h₁
    linarith [norm_nonneg x,h x]
  have hl (x) : ‖x‖ ≤ 2 * ‖A x‖ := by
    have h₁ := norm_sub_le (A x) (A x - x)
    rw [sub_sub_cancel] at h₁
    linarith [h x]
  have hi : Function.Injective A := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hf := hl x
    rw [hx,norm_zero,mul_zero] at hf
    exact norm_eq_zero.mp (le_antisymm hf (norm_nonneg _))
  let T := LinearEquiv.ofBijective A ⟨hi,(LinearMap.injective_iff_surjective.mp hi)⟩
  refine ⟨T,rfl,hu,fun x => ?_⟩
  have h₂ : ‖T.symm x‖ ≤ 2 * ‖T (T.symm x)‖ := hl _
  simpa using h₂

theorem transport (h : Tendsto (fun n => proj (E n)) atTop (𝓝 p))
    (hc : IsCompl P (space p)) (H : Submodule ℂ W)
    (hp : space p ≤ H) (he : ∀ n, E n ≤ H) :
    ∀ᶠ n in atTop, Nonempty (BoundedTransport (space p) P H (E n)) := by
  let A : W →L[ℂ] space p := ((space p).linearProjOfIsCompl P hc.symm).toContinuousLinearMap
  let g : W →L[ℂ] W := (space p).subtypeL.comp A
  have hg (x : W) : g x ∈ space p := (A x).property
  have hb (x : W) (hx : x ∈ space p) : g x = x := by
    have h' : A x = ⟨x,hx⟩ := linearProjOfIsCompl_apply_left hc.symm ⟨x,hx⟩
    exact congrArg Subtype.val h'
  have hz (x : W) (hx : x ∈ P) : g x = 0 := by
    have h' : A x = 0 := linearProjOfIsCompl_apply_right hc.symm ⟨x,hx⟩
    exact congrArg Subtype.val h'
  have hlim : Tendsto (fun n => ‖proj (E n) - p‖ * ‖g‖) atTop (𝓝 0) := by
    simpa using ((h.sub_const p).norm.mul_const ‖g‖)
  filter_upwards [same_rank h,hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with n hn hsmall
  let U := (proj (E n) - p).comp g
  let a : W →ₗ[ℂ] W := LinearMap.id + U.toLinearMap
  have bound (x : W) : ‖a x - x‖ ≤ 1/2 * ‖x‖ := by
    change ‖x + U x - x‖ ≤ _
    rw [add_sub_cancel_left]
    exact (U.le_opNorm x).trans (mul_le_mul_of_nonneg_right
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans hsmall.le) (norm_nonneg _))
  obtain ⟨T,ht,hu,hl⟩ := small_equiv a bound
  have eq (x : W) : T x = x + (proj (E n) (g x) - p (g x)) :=
    LinearMap.congr_fun ht x
  refine ⟨T,hu,hl,fun x hx => by rw [eq,hz x hx,map_zero,map_zero,sub_zero,add_zero],?_,?_⟩
  · apply eq_of_le_of_finrank_eq
    · rintro _ ⟨x,hx,rfl⟩
      change T x ∈ E n
      rw [eq,hb _ hx,idempotent h hx,add_sub_cancel]
      exact proj_mem _ _
    · rw [LinearEquiv.finrank_map_eq,hn]
  · apply eq_of_le_of_finrank_eq
    · rintro _ ⟨x,hx,rfl⟩
      change T x ∈ H
      rw [eq,idempotent h (hg _)]
      exact H.add_mem hx (H.sub_mem (he n (proj_mem _ _)) (hp (hg _)))
    · rw [LinearEquiv.finrank_map_eq]

end TateToHodge.MovingKernel
