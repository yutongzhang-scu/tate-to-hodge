import TateToHodge.Ground
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.GroupTheory.GroupAction.Basic

/-! # Analytic continuation and the integral orbit argument of Corollary 4.2

The tests for membership may use different frames on different open sets.
The proof uses Baire's theorem on the cover to find a germ with interior.
This avoids a separate dimension theorem for the germ of a finite map.
-/

namespace TateToHodge.Continuation
open Set Topology Filter MulAction

variable {X : Type*} [TopologicalSpace X] {S : Set X}

/-- Local equations in a frame of the quotient bundle. No global frame is needed. -/
structure Equations (S : Set X) where
  atlas : Ground.Atlas X
  count : X → ℕ
  test : (x : X) → Fin (count x) → X → ℂ
  continuous : ∀ x i, ContinuousOn (test x i) (atlas.map x '' atlas.domain x)
  analytic : ∀ x i, AnalyticOnNhd ℂ (test x i ∘ atlas.map x) (atlas.domain x)
  locus : ∀ x y, y ∈ atlas.map x '' atlas.domain x → (y ∈ S ↔ ∀ i, test x i y = 0)

theorem Equations.closed (e : Equations S) : IsClosed S := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have h := e.atlas.cover x
  obtain ⟨i,hi⟩ := not_forall.mp (mt (e.locus x x (mem_of_mem_nhds h)).mpr hx)
  have hc := (e.continuous x i).continuousAt h
  filter_upwards [h, hc.preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds hi)]
    with y hy hy'
  exact fun hys => hy' ((e.locus x y hy).mp hys i)

theorem Equations.full [PreconnectedSpace X] (e : Equations S)
    (hi : (interior S).Nonempty) : S = univ := by
  have hclosed : IsClosed (interior S) := by
    apply isClosed_of_closure_subset
    intro x hx
    obtain ⟨_,⟨z,hz,rfl⟩,hz'⟩ := mem_closure_iff_nhds.mp hx _ (e.atlas.cover x)
    have hm := (e.atlas.continuous x).continuousAt ((e.atlas.op x).mem_nhds hz)
    have hall (i : Fin (e.count x)) :
        EqOn (e.test x i ∘ e.atlas.map x) (fun _ => 0) (e.atlas.domain x) := by
      apply (e.analytic x i).eqOn_of_preconnected_of_eventuallyEq
        analyticOnNhd_const (e.atlas.connected x) hz
      filter_upwards [(e.atlas.op x).mem_nhds hz,
        hm.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hz')] with u hu hs
      exact (e.locus x _ (mem_image_of_mem _ hu)).mp hs i
    apply mem_interior_iff_mem_nhds.mpr
    refine mem_of_superset (e.atlas.cover x) ?_
    rintro _ ⟨z,hz,rfl⟩
    exact (e.locus x _ (mem_image_of_mem _ hz)).mpr (fun i => hall i hz)
  have ht := IsClopen.eq_univ ⟨hclosed,isOpen_interior⟩ hi
  exact univ_subset_iff.mp (ht ▸ (interior_subset : interior S ⊆ S))

variable {T G V : Type*} [Group G] [MulAction G V]

/-- Pullback of the marked local system to the universal cover. Points of
the branch image carry a class obtained by flat transport from the initial
one. Evaluation at lifts over the base point implements monodromy. -/
structure Marking (G : Type*) [Group G] [MulAction G V] (x : V)
    (hodge : Set V) (image : Set T) where
  U : Type
  [top : TopologicalSpace U]
  [connected : PreconnectedSpace U]
  [baire : BaireSpace U]
  base : G → U
  proj : U → T
  locus : V → Set U
  holomorphic : ∀ w, Equations (locus w)
  transport : ∀ u, proj u ∈ image → ∃ w : orbit G x, u ∈ locus w.val
  monodromy : ∀ g w, base g ∈ locus w ↔ g • w ∈ hodge

attribute [instance] Marking.top Marking.connected Marking.baire

theorem Marking.continue_orbit {x : V} {hodge : Set V} {image : Set T}
    (m : Marking G x hodge image) [Countable V] (h : image = univ) :
    ∀ g : G, g • x ∈ hodge := by
  letI : Nonempty m.U := ⟨m.base 1⟩
  have hc (w : orbit G x) : IsClosed (m.locus w.val) := (m.holomorphic _).closed
  have hu : (⋃ w : orbit G x, m.locus w.val) = univ := by
    exact eq_univ_of_forall fun u => mem_iUnion.mpr (m.transport u (univ_subset_iff.mpr h (mem_univ _)))
  obtain ⟨w,hw⟩ := nonempty_interior_of_iUnion_of_closed hc hu
  have he := (m.holomorphic w.val).full hw
  obtain ⟨a,ha⟩ := w.property
  intro g
  have hz := (m.monodromy (g * a⁻¹) w.val).mp (by rw [he]; trivial)
  simpa only [← ha, ← mul_smul, inv_mul_cancel_right] using hz

/-- Clear all denominators simultaneously, including the empty coordinate family. -/
theorem denominators {n : ℕ} (x : Fin n → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∀ i, ∃ z : ℤ, (N:ℚ) * x i = z := by
  refine ⟨∏ i, (x i).den, Finset.prod_pos fun _ _ => Rat.den_pos _, ?_⟩
  intro i
  obtain ⟨b,hb⟩ := Finset.dvd_prod_of_mem (fun j => (x j).den) (Finset.mem_univ i)
  refine ⟨(b:ℤ) * (x i).num, ?_⟩
  rw [hb, Nat.cast_mul, mul_comm (↑(x i).den : ℚ), mul_assoc, Rat.den_mul_eq_num]
  simp

/-- Polarization restricted to the real (0,0) space and the real extensions
of the integral coordinate functionals. -/
structure Positive {n : ℕ} (c : V → Fin n → ℚ) (H : Set V) (form : V → ℝ) where
  E : Type
  [norm : NormedAddCommGroup E]
  [mod : NormedSpace ℝ E]
  [dim : FiniteDimensional ℝ E]
  includeH : H → E
  extension : E →ₗ[ℝ] (Fin n → ℝ)
  matches_coord : ∀ y : H, ∀ j, extension (includeH y) j = c y.val j
  square : ∀ y : H, form y.val = ‖includeH y‖ ^ 2

attribute [instance] Positive.norm Positive.mod Positive.dim

theorem Positive.bounded {n : ℕ} {c : V → Fin n → ℚ} {H : Set V} {form : V → ℝ}
    (p : Positive c H form) (x : H) (N : ℕ) :
    ∃ B : ℤ, ∀ y ∈ H, form y = form x.val →
      ∀ j, -(B:ℚ) ≤ (N:ℚ) * c y j ∧ (N:ℚ) * c y j ≤ B := by
  have hc := isCompact_sphere (0 : p.E) ‖p.includeH x‖
  obtain ⟨b,hb⟩ := hc.bddAbove_image (p.extension.continuous_of_finiteDimensional.norm.continuousOn)
  obtain ⟨B,hB⟩ := exists_int_ge ((N:ℝ) * b)
  refine ⟨B,?_⟩
  intro y hy hf j
  let z : H := ⟨y,hy⟩
  have hs : ‖p.includeH z‖ ^ 2 = ‖p.includeH x‖ ^ 2 :=
    (p.square z).symm.trans (hf.trans (p.square x))
  have hm : p.includeH z ∈ Metric.sphere (0:p.E) ‖p.includeH x‖ := by
    rw [Metric.mem_sphere,dist_zero_right]
    nlinarith [norm_nonneg (p.includeH x),norm_nonneg (p.includeH z)]
  have hl := (norm_le_pi_norm (p.extension (p.includeH z)) j).trans
    (hb (mem_image_of_mem _ hm))
  rw [Real.norm_eq_abs, p.matches_coord] at hl
  have hh : |(N:ℝ) * (c y j : ℝ)| ≤ (B:ℝ) := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg N)]
    exact (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg N)).trans hB
  exact_mod_cast abs_le.mp hh

end TateToHodge.Continuation
