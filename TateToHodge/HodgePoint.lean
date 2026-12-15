import TateToHodge.ArithmeticOrbit
import TateToHodge.Ground
import TateToHodge.Escape

/-! # Hodge points on smooth slices
A local defect is the sum over the nonzero Hodge indices. A moving family
has no isolation assumption. The fixed-part property is used component by
component after verifying integral invariance by injectivity of comparison.
-/
namespace TateToHodge.HodgePoint
open Set Filter Topology MulAction

variable {X : Type} [TopologicalSpace X]

/-- Squared Hodge norms are taken in one marking. Values outside the chart
are arbitrary. -/
structure Defect (X : Type) [TopologicalSpace X] where
  chart : Set X
  op : IsOpen chart
  n : ℕ
  value : Fin n → X → ℝ
  nonneg : ∀ i x, x ∈ chart → 0 ≤ value i x
  cont : ∀ i, ContinuousOn (value i) chart

namespace Defect
variable (d : Defect X)

def Hodge (x : X) : Prop := ∀ i, d.value i x = 0

noncomputable def sum (x : X) := ∑ i, d.value i x

theorem zero {x : X} (hx : x ∈ d.chart) : d.sum x = 0 ↔ d.Hodge x := by
  rw [sum,Finset.sum_eq_zero_iff_of_nonneg (fun i _ => d.nonneg i x hx)]
  simp [Hodge]

theorem positive {x : X} (hx : x ∈ d.chart) (hn : ¬ d.Hodge x) : 0 < d.sum x :=
  lt_of_le_of_ne (Finset.sum_nonneg fun i _ => d.nonneg i x hx)
    (Ne.symm (mt (d.zero hx).mp hn))

theorem continuous : ContinuousOn d.sum d.chart :=
  continuousOn_finset_sum _ (fun i _ => d.cont i)

end Defect

/-- Input on a positive-dimensional geometric component. A submersion has
a neighbourhood in its image. Chevalley's theorem supplies constructibility
on the affine line (finite or cofinite). -/
structure Sheet (X : Type) [TopologicalSpace X] where
  Z : Type
  [top : TopologicalSpace Z]
  [connected : PathConnectedSpace Z]
  map : Z → X
  continuous : Continuous map
  start : Z
  coord : X → ℂ
  regular : Continuous coord
  submersive : Set.range (coord ∘ map) ∈ 𝓝 (coord (map start))
  constructible : (Set.range (coord ∘ map)).Finite ∨ (Set.range (coord ∘ map))ᶜ.Finite

attribute [instance] Sheet.top Sheet.connected

namespace Sheet
variable (s : Sheet X)

def component (U : Set X) : Escape.Component X U (s.map s.start) where
  Z := s.Z
  map := s.map
  continuous := s.continuous
  start := s.start
  sheet := rfl
  coord := s.coord
  regular := s.regular.continuousOn
  infinite _ := infinite_of_mem_nhds _ s.submersive
  constructible _ := s.constructible

def path {z : s.Z} (γ : Path s.start z) : Path (s.map s.start) (s.map z) :=
  γ.map s.continuous

end Sheet

variable {d : Defect X} {x : X}

/-- The specialization and the fixed part are given for the marked row
whether or not it is isolated. A common Betti lattice is embedded in its
dyadic realization at the chosen marking. -/
structure Motion (d : Defect X) (x : X) where
  G : Type
  V : Type
  [group : Group G]
  [add : AddCommGroup V]
  [mod : Module ℚ_[2] V]
  [finite : FiniteDimensional ℚ_[2] V]
  [action : MulAction G V]
  H : ℕ → Subgroup G
  lattice : Type
  realization : lattice → V
  faithful : Function.Injective realization
  row : lattice
  arithmetic : ArithmeticOrbit.Inputs ℚ_[2] H (realization row)
  sheet : ℕ → Sheet X
  converge : Tendsto (fun n => (sheet n).map (sheet n).start) atTop (𝓝 x)
  loopGroup : ℕ → Type
  [loop : ∀ n, Group (loopGroup n)]
  [transport : ∀ n, MulAction (loopGroup n) lattice]
  comparison : ∀ n (g : loopGroup n), ∃ h ∈ H n,
    realization (g • row) = h • realization row
  fixedPart : ∀ n, (∀ g : loopGroup n, g • row = row) →
    ∀ z (γ : Path (sheet n).start z) (t : unitInterval),
    (∀ u < t, (sheet n).path γ u ∈ d.chart) →
    (sheet n).path γ t ∈ d.chart → ∀ i,
      d.value i ((sheet n).path γ t) = d.value i ((sheet n).map (sheet n).start)

attribute [instance] Motion.group Motion.add Motion.mod Motion.finite Motion.action
  Motion.loop Motion.transport

namespace Motion
variable (m : Motion d x)

theorem invariant : ∀ᶠ n in atTop, ∀ g : m.loopGroup n, g • m.row = m.row := by
  filter_upwards [ArithmeticOrbit.fixed m.arithmetic] with n hn
  intro g
  obtain ⟨h,hh,he⟩ := m.comparison n g
  exact m.faithful (he.trans (hn hh))

include m in
/-- Compactness forces every such motion through a Hodge point to meet
a second Hodge point in every neighbourhood. -/
theorem not_isolated [LocallyCompactSpace X] [RegularSpace X] (hx : x ∈ d.chart)
    (hz : d.Hodge x) (iso : ∀ᶠ y in 𝓝 x, d.Hodge y → y = x) : False := by
  obtain ⟨U,hU,hu,hxu⟩ := mem_nhds_iff.mp (iso.and (d.op.mem_nhds hx))
  obtain ⟨B,hB,hxB,hcl,hc⟩ := exists_open_between_and_isCompact_closure
    isCompact_singleton hu (singleton_subset_iff.mpr hxu)
  have hb : x ∈ B := hxB (mem_singleton _)
  have hsub : closure B ⊆ d.chart := fun _ hy => (hU (hcl hy)).2
  let S := {z : ↥(closure B) | (z : X) ∈ frontier B}
  let δ : ↥(closure B) → ℝ := fun y => d.sum y
  have hd : Continuous δ := continuousOn_iff_continuous_restrict.mp (d.continuous.mono hsub)
  have hpos : ∀ z ∈ S, 0 < δ z := by
    intro z hfront
    apply d.positive (hsub z.property)
    intro hzero
    have hzx := (hU (hcl z.property)).1 hzero
    exact hfront.2 (by rw [hB.interior_eq,hzx]; exact hb)
  have hin := m.converge.eventually (hB.mem_nhds hb)
  have hS : S.Nonempty := by
    obtain ⟨n,hn⟩ := hin.exists
    obtain ⟨z,hz'⟩ := Escape.leaves ((m.sheet n).component B) hc
    obtain ⟨γ⟩ := PathConnectedSpace.joined (m.sheet n).start z
    obtain ⟨t,ht,_⟩ := Isolation.first_exit hB ((m.sheet n).path γ) hn hz'
    exact ⟨⟨_,frontier_subset_closure ht⟩,ht⟩
  obtain ⟨z,_,hp,hmin⟩ := Isolation.compact_positive_minimum S
    (Isolation.isCompact_frontier_subtype hc) δ hd.continuousOn hS hpos
  have hlim := (d.continuous.continuousAt (d.op.mem_nhds hx)).tendsto.comp m.converge
  rw [(d.zero hx).mpr hz] at hlim
  obtain ⟨n,hn,hi,hs⟩ := (hin.and (m.invariant.and (hlim.eventually (gt_mem_nhds hp)))).exists
  obtain ⟨y,hy⟩ := Escape.leaves ((m.sheet n).component B) hc
  obtain ⟨γ⟩ := PathConnectedSpace.joined (m.sheet n).start y
  obtain ⟨t,ht,ht'⟩ := Isolation.first_exit hB ((m.sheet n).path γ) hn hy
  have hm := hmin ⟨_,frontier_subset_closure ht⟩ ht
  have he := m.fixedPart n hi y γ t (fun u hu => hsub (subset_closure (ht' u hu)))
    (hsub (frontier_subset_closure ht))
  change δ z ≤ d.sum ((m.sheet n).path γ t) at hm
  unfold Defect.sum at hm
  simp_rw [he] at hm
  exact (not_lt_of_ge hm) hs

end Motion
end TateToHodge.HodgePoint
