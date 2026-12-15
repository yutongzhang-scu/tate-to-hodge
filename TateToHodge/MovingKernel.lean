import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.PiL2
import TateToHodge.Adapted

/-! # The Grassmannian step in the two lemmas of Section 3

Real kernels are used after complexification. Their projections lie in the
unit ball of a finite-dimensional space of operators. The limit is idempotent.
Neither an abstract compact space of kernels nor constancy of the dimension
of the limit is required as an input.
-/
namespace TateToHodge.MovingKernel
open Module Filter Topology Submodule
noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W]

def proj (B : Submodule ℂ W) : W →L[ℂ] W := B.subtypeL.comp B.orthogonalProjection

theorem proj_mem (B : Submodule ℂ W) (x : W) : proj B x ∈ B :=
  (B.orthogonalProjection x).property

theorem proj_eq {B : Submodule ℂ W} {x : W} (hx : x ∈ B) : proj B x = x :=
  orthogonalProjection_eq_self_iff.mpr hx

theorem compact (E : ℕ → Submodule ℂ W) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ p : W →L[ℂ] W,
      Tendsto (fun n => proj (E (s n))) atTop (𝓝 p) := by
  letI := FiniteDimensional.proper ℂ (W →L[ℂ] W)
  have hm (n : ℕ) : proj (E n) ∈ Metric.closedBall (0 : W →L[ℂ] W) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_one₀ (E n).norm_subtypeL_le (norm_nonneg _) (E n).orthogonalProjection_norm_le)
  obtain ⟨p,_,s,hs,h⟩ := (isCompact_closedBall _ _).tendsto_subseq hm
  exact ⟨s,hs,p,h⟩

def space (p : W →L[ℂ] W) := LinearMap.range p.toLinearMap

variable {E : ℕ → Submodule ℂ W} {p : W →L[ℂ] W}
    (h : Tendsto (fun n => proj (E n)) atTop (𝓝 p))

include h in
theorem evaluate {v : ℕ → W} {x : W} (hv : Tendsto v atTop (𝓝 x)) :
    Tendsto (fun n => proj (E n) (v n)) atTop (𝓝 (p x)) := by
  have hc : Continuous (fun a : (W →L[ℂ] W) × W => a.1 a.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (hc.tendsto (p,x)).comp (h.prodMk_nhds hv)

include h in
theorem idempotent {x : W} (hx : x ∈ space p) : p x = x := by
  obtain ⟨y,rfl⟩ := hx
  have hy := evaluate h (tendsto_const_nhds (x := y))
  have hyy := evaluate h hy
  exact tendsto_nhds_unique (hyy.congr (fun n => proj_eq (proj_mem (E n) y))) hy

include h in
theorem kernel (e : W →ₗ[ℂ] ℂ) (he : ∀ n, E n ≤ LinearMap.ker e) :
    space p ≤ LinearMap.ker e := by
  rintro _ ⟨y,rfl⟩
  apply LinearMap.mem_ker.mpr
  have h₁ := (e.continuous_of_finiteDimensional.tendsto _).comp
    (evaluate h (tendsto_const_nhds (x := y)))
  exact tendsto_nhds_unique h₁ (tendsto_const_nhds.congr
    (fun n => (LinearMap.mem_ker.mp (he n (proj_mem _ y))).symm))

include h in
theorem stable (c : W → W) (hc : Continuous c)
    (hr : ∀ n x, x ∈ E n → c x ∈ E n) :
    ∀ x ∈ space p, c x ∈ space p := by
  rintro _ ⟨y,rfl⟩
  have h₁ := (hc.tendsto _).comp (evaluate h (tendsto_const_nhds (x := y)))
  refine ⟨_,show p (c (p y)) = c (p y) from ?_⟩
  exact tendsto_nhds_unique ((evaluate h h₁).congr
    (fun n => proj_eq (hr _ _ (proj_mem (E n) y)))) h₁

/-- A perturbation of norm less than one cannot kill a nonzero fixed vector. -/
theorem rank_le (a b : W →L[ℂ] W) (hclose : ‖a-b‖ < 1)
    (A B : Submodule ℂ W) (ha : ∀ x ∈ A, a x = x) (hb : ∀ x, b x ∈ B) :
    finrank ℂ A ≤ finrank ℂ B := by
  let f : A →ₗ[ℂ] B := LinearMap.codRestrict B (b.toLinearMap.comp A.subtype)
    (fun x => hb x)
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  apply (injective_iff_map_eq_zero f).mpr
  intro x hx
  have hx' : b x = 0 := congrArg Subtype.val hx
  by_contra hn
  have hp : 0 < ‖(x : W)‖ := norm_pos_iff.mpr (fun hz => hn (Subtype.ext hz))
  have hg := (a-b).le_opNorm (x : W)
  rw [ContinuousLinearMap.sub_apply, ha _ x.property, hx', sub_zero] at hg
  exact (not_lt_of_ge hg) (by simpa using mul_lt_mul_of_pos_right hclose hp)

include h in
theorem same_rank : ∀ᶠ n in atTop, finrank ℂ (E n) = finrank ℂ (space p) := by
  filter_upwards [Metric.tendsto_nhds.mp h 1 one_pos] with n hn
  rw [dist_eq_norm] at hn
  exact le_antisymm
    (rank_le _ _ hn _ _ (fun _ hx => proj_eq hx) (fun x => ⟨x,rfl⟩))
    (rank_le _ _ (by rwa [norm_sub_rev]) _ _ (fun _ hx => idempotent h hx) (proj_mem _))

include h in
theorem codim (q : ℕ) (hq : ∀ n, finrank ℂ (W ⧸ E n) = q) :
    finrank ℂ (W ⧸ space p) = q := by
  obtain ⟨n,hn⟩ := (same_rank h).exists
  have h₁ := (space p).finrank_quotient_add_finrank
  have h₂ := (E n).finrank_quotient_add_finrank
  rw [hn,hq] at h₂
  exact Nat.add_right_cancel (h₁.trans h₂.symm)

end
end TateToHodge.MovingKernel

namespace TateToHodge.MovingKernel
open Module Filter Topology Submodule

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] {E : ℕ → Submodule ℂ W} {p : W →L[ℂ] W}

/-- A uniform norm bound for the inverse of addition on the two summands.
Equipping the moving summand with any orthonormal basis and the fixed one
with any fixed adapted basis recovers the simultaneous frame criterion. -/
def Transverse (P : Submodule ℂ W) (E : ℕ → Submodule ℂ W) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, IsCompl P (E n) ∧
    ∀ x ∈ P, ∀ y ∈ E n, ‖x‖ + ‖y‖ ≤ C * ‖x+y‖

theorem transverse (h : Tendsto (fun n => proj (E n)) atTop (𝓝 p))
    {P : Submodule ℂ W} (hc : IsCompl P (space p)) : Transverse P E := by
  let A : W →L[ℂ] P := (P.linearProjOfIsCompl (space p) hc).toContinuousLinearMap
  have hA (x : W) (hx : x ∈ P) : ‖A x‖ = ‖x‖ := by
    have hx' : A x = ⟨x,hx⟩ := linearProjOfIsCompl_apply_left hc ⟨x,hx⟩
    rw [hx']
    rfl
  have hp (y : W) : A (p y) = 0 :=
    linearProjOfIsCompl_apply_right hc ⟨p y,⟨y,rfl⟩⟩
  have hlim : Tendsto (fun n => ‖A‖ * ‖proj (E n) - p‖) atTop (𝓝 0) := by
    simpa using ((h.sub_const p).norm.const_mul ‖A‖)
  refine ⟨4 * ‖A‖ + 3,by positivity,?_⟩
  filter_upwards [same_rank h,hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with n hn hsmall
  have hb (x : W) (hx : x ∈ P) (y : W) (hy : y ∈ E n) :
      ‖x‖ + ‖y‖ ≤ (4 * ‖A‖ + 3) * ‖x+y‖ := by
    have hy' : ‖A y‖ ≤ 1/2 * ‖y‖ := by
      calc
        _ = ‖A ((proj (E n) - p) y)‖ := by
          rw [ContinuousLinearMap.sub_apply, proj_eq hy, map_sub, hp, sub_zero]
        _ ≤ _ := (A.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
          ((proj (E n) - p).le_opNorm y) (norm_nonneg _)).trans (by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hsmall.le (norm_nonneg _)))
    have ht := norm_sub_le (A (x+y)) (A y)
    rw [map_add, add_sub_cancel_right, hA x hx] at ht
    have ht' := norm_sub_le (x+y) x
    rw [add_sub_cancel_left] at ht'
    have h₁ := A.le_opNorm (x+y)
    rw [map_add] at h₁
    linarith
  have hd : Disjoint P (E n) := by
    refine disjoint_def.mpr fun x hx hy => ?_
    have hh := hb x hx (-x) ((E n).neg_mem hy)
    rw [add_neg_cancel,norm_zero,mul_zero,norm_neg] at hh
    exact norm_eq_zero.mp (by linarith [norm_nonneg x])
  refine ⟨⟨hd,codisjoint_iff.mpr (eq_top_of_finrank_eq ?_)⟩,hb⟩
  have h₁ := P.finrank_sup_add_finrank_inf_eq (E n)
  have h₂ := P.finrank_sup_add_finrank_inf_eq (space p)
  rw [hd.eq_bot,finrank_bot,hn] at h₁
  rw [hc.inf_eq_bot,finrank_bot,hc.sup_eq_top,finrank_top] at h₂
  omega

/-- The dimensions of all the lifted steps agree on one tail. -/
theorem ranks {P : Submodule ℂ W} (ht : Transverse P E)
    (hd : Disjoint P (space p)) :
    ∀ᶠ n in atTop, ∀ D : Submodule ℂ W, D ≤ P →
      finrank ℂ (D.map (E n).mkQ) = finrank ℂ (D.map (space p).mkQ) := by
  obtain ⟨_,_,h⟩ := ht
  exact h.mono fun n hn D hD =>
    Adapted.moving_image _ _ hn.1.disjoint hd D hD

end TateToHodge.MovingKernel
