import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.DenselyOrdered

/-!
# First exit and isolated Hodge loci

Topological step in the proof of Theorem HL. A sequence of points in a chart
has defect tending to zero. The original marking and defect need only be
continued through the first boundary point of a local chart ball. A positive
minimum on that compact boundary then rules out paths with constant defect
escaping from all sufficiently late points.

The fixed-part theorem supplies constancy along these local path prefixes.
The affine-coordinate argument supplies paths leaving the ball. Both inputs
remain explicit hypotheses.
-/

namespace TateToHodge.Isolation

open Set unitInterval Filter Topology

variable {X : Type*} [TopologicalSpace X] {a b : X} {U : Set X}

/-- A continuous function attains a strictly positive minimum on a nonempty
compact set where it is pointwise positive. -/
theorem compact_positive_minimum
    {Y : Type*} [TopologicalSpace Y]
    (s : Set Y) (hs : IsCompact s) (d : Y → ℝ)
    (hd : ContinuousOn d s) (hne : s.Nonempty)
    (hpos : ∀ y ∈ s, 0 < d y) :
    ∃ z ∈ s, 0 < d z ∧ ∀ y ∈ s, d z ≤ d y := by
  obtain ⟨z, hz, hmin⟩ := hs.exists_isMinOn hne hd
  exact ⟨z, hz, hpos z hz, fun _ hy => hmin hy⟩

/-- The first point of a path outside an open set lies on its frontier.
Every earlier point remains in the open set, even if the path later re-enters. -/
theorem first_exit (hU : IsOpen U) (γ : Path a b) (ha : a ∈ U) (hb : b ∉ U) :
    ∃ t : unitInterval, γ t ∈ frontier U ∧ ∀ s < t, γ s ∈ U := by
  have hc : IsClosed (γ ⁻¹' Uᶜ) := hU.isClosed_compl.preimage γ.continuous
  have hn : (γ ⁻¹' Uᶜ).Nonempty := ⟨1, by simpa using hb⟩
  obtain ⟨t, ht, hleast⟩ := hc.isCompact.exists_isLeast hn
  have hbefore : ∀ s < t, γ s ∈ U := by
    intro s hs
    by_contra h
    exact (not_le_of_gt hs) (hleast h)
  have ht0 : (0 : unitInterval) < t := by
    refine lt_of_le_of_ne (show (0 : unitInterval) ≤ t from t.property.1) ?_
    intro ht0
    subst t
    exact ht (by simpa using ha)
  have hsub : Iio t ⊆ γ ⁻¹' closure U := fun s hs => subset_closure (hbefore s hs)
  have hcl := closure_minimal hsub (isClosed_closure.preimage γ.continuous)
  rw [closure_Iio' (show (Iio t).Nonempty from ⟨0, ht0⟩)] at hcl
  refine ⟨t, ⟨hcl (mem_Iic.mpr le_rfl), ?_⟩, hbefore⟩
  exact fun h => ht (interior_subset h)

/-- The marked defect remains constant along the path up to its first exit
from the chart. `d` is only evaluated on the chart closure. -/
def ConstantUntilExit (U : Set X) (d : ↥(closure U) → ℝ)
    (a : X) (ha : a ∈ U) (γ : Path a b) : Prop :=
  ∀ t : unitInterval, (∀ s < t, γ s ∈ U) →
    ∀ ht : γ t ∈ closure U,
      d ⟨γ t, ht⟩ = d ⟨a, subset_closure ha⟩

/-- An escaping path begins at a point in the chart and is constant in defect
through its first boundary point. -/
def Escapes (U : Set X) (d : ↥(closure U) → ℝ)
    (a : X) (ha : a ∈ U) : Prop :=
  ∃ b, b ∉ U ∧ ∃ γ : Path a b, ConstantUntilExit U d a ha γ

/-- The boundary is a closed subset of the compact closure, so it is compact. -/
theorem isCompact_frontier_subtype
    (hc : IsCompact (closure U)) :
    IsCompact {z : ↥(closure U) | (z : X) ∈ frontier U} := by
  letI : CompactSpace (↥(closure U)) := isCompact_iff_compactSpace.mp hc
  exact (isClosed_frontier.preimage continuous_subtype_val).isCompact

/-- If a sequence is eventually in the open chart and its defect tends to
zero, positivity on the compact boundary makes constant-defect escapes
impossible eventually. This is the first-boundary-crossing argument. -/
theorem eventually_no_escape_of_defect_tendsto
    (hU : IsOpen U) (hc : IsCompact (closure U))
    (hp : (frontier U).Nonempty)
    (d : ↥(closure U) → ℝ) (hd : Continuous d)
    (hpos : ∀ y (hy : y ∈ frontier U),
      0 < d ⟨y, frontier_subset_closure hy⟩)
    (p : ℕ → ↥(closure U))
    (hin : ∀ᶠ n in atTop, (p n : X) ∈ U)
    (hlim : Tendsto (fun n => d (p n)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ ha : (p n : X) ∈ U, ¬ Escapes U d (p n : X) ha := by
  let S : Set ↥(closure U) := {z | (z : X) ∈ frontier U}
  have hScompact : IsCompact S := isCompact_frontier_subtype hc
  have hSne : S.Nonempty := by
    rcases hp with ⟨y, hy⟩
    exact ⟨⟨y, frontier_subset_closure hy⟩, hy⟩
  have hposS : ∀ z ∈ S, 0 < d z := by
    intro z hz
    exact hpos z hz
  obtain ⟨z, hzS, hm, hmin⟩ := compact_positive_minimum S hScompact d hd.continuousOn hSne hposS
  have hsmall : ∀ᶠ n in atTop, d (p n) < d z :=
    hlim.eventually (gt_mem_nhds hm)
  filter_upwards [hin, hsmall] with n hnin hsmalln
  intro ha
  intro hEsc
  obtain ⟨b, hb, γ, hconst⟩ := hEsc
  obtain ⟨t, hfront, hbefore⟩ := first_exit hU γ ha hb
  let zt : ↥(closure U) := ⟨γ t, frontier_subset_closure hfront⟩
  have hbd : d z ≤ d zt := hmin zt hfront
  have hval : d zt = d (p n) := hconst t hbefore zt.property
  rw [hval] at hbd
  exact (not_le_of_gt hsmalln) hbd

end TateToHodge.Isolation
