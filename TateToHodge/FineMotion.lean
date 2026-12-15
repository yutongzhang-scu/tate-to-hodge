import TateToHodge.SliceDescent
import TateToHodge.MarkedFlags
import TateToHodge.FixedPart
import Mathlib.Topology.LocallyConstant.Basic
import TateToHodge.PeriodField

/-! # The choice of coordinate and the fixed part on a fine sheet

A regular coordinate transcendental over the ground field is selected
from the given affine marking. Submersivity is used in its local section
form. Continuity, Chevalley's theorem and fixed-part comparison are
separate, with a flat polarization on the marked fiber.
-/
noncomputable section
namespace TateToHodge.FineMotion
open HodgePoint SliceDescent Set Filter Topology

theorem transcendental {z : ℂ} (hz : z ∉ kbar) : Transcendental kbar z := by
  letI : Algebra.IsAlgebraic ℚ kbar := by
    change Algebra.IsAlgebraic ℚ (algebraicClosure ℚ ℂ)
    infer_instance
  exact (Algebra.IsAlgebraic.transcendental_iff ℚ kbar).mp
    (fun h => hz (mem_kbar.mpr h))

theorem choose_coordinate {n : ℕ} (x : Fin n → ℂ)
    (h : ¬ ∃ a : Fin n → kbar, liftPoint a = x) :
    ∃ i, Transcendental kbar (x i) := by
  by_contra! hn
  apply h
  have ha (i : Fin n) : x i ∈ kbar := by
    by_contra ht
    exact hn i (transcendental ht)
  exact ⟨fun i => ⟨_,ha i⟩,rfl⟩

variable {X : Type} [TopologicalSpace X] {n : ℕ} (a : X → Fin n → ℂ)
  (i : Fin n) (x : X) (err : ℝ)

/-- The local section has values on the chosen sheet, over a disc of
positive radius. The affine-line image is the image of the whole
component, with its constructibility supplied by Chevalley's theorem. -/
structure Component where
  Z : Type
  [top : TopologicalSpace Z]
  [connected : PathConnectedSpace Z]
  b : Z → X
  cont : Continuous b
  sheet : Set Z
  z : Z
  start : z ∈ sheet
  fine : ∀ p ∈ sheet, dist (a (b p)) (a x) ≤ err
  radius : ℝ
  positive : 0 < radius
  localSection : ℂ → Z
  lift : ∀ w ∈ Metric.ball (a (b z) i) radius,
    localSection w ∈ sheet ∧ a (b (localSection w)) i = w
  chevall : (Set.range fun p => a (b p) i).Finite ∨ (Set.range fun p => a (b p) i)ᶜ.Finite

attribute [instance] Component.top Component.connected

variable {a i x err}

def Component.toSheet (s : Component a i x err) (ha : IsEmbedding a) : Sheet X where
  Z := s.Z
  map := s.b
  continuous := s.cont
  start := s.z
  coord y := a y i
  regular := (continuous_apply i).comp ha.continuous
  submersive := mem_of_superset (Metric.ball_mem_nhds _ s.positive)
    (fun w hw => ⟨s.localSection w,(s.lift w hw).2⟩)
  constructible := s.chevall

variable {U : Type} [AddCommGroup U] [Module ℂ U]
  {e : U →ₗ[ℂ] ℂ} {d : WeightZero.Mark X U e}

/-- Data for the chosen marked pullback, before the orbit lemma. -/
structure Pullback (a : X → Fin n → ℂ) (i : Fin n) (x : X) (d : WeightZero.Mark X U e) where
  embedding : IsEmbedding a
  G : Type
  V : Type
  [group : Group G]
  [add : AddCommGroup V]
  [mod : Module ℚ_[2] V]
  [finite : FiniteDimensional ℚ_[2] V]
  [action : MulAction G V]
  H : ℕ → Subgroup G
  lattice : Type
  realize : lattice → V
  faithful : Function.Injective realize
  row : lattice
  size : ℕ
  C : MatrixPeriods.GroupOf size
  presentation : MarkedFlags.Presentation ℚ_[2] H (realize row) e (d.first x) (a x) i C
  parts : ∀ k, Component a i x (presentation.data.err k)
  marked : ∀ k, (parts k).b (parts k).z ∈ d.chart
  loops : ℕ → Type
  [loop : ∀ k, Group (loops k)]
  [move : ∀ k, MulAction (loops k) lattice]
  comparison : ∀ k (g : loops k), ∃ h ∈ H k, realize (g • row) = h • realize row
  betti : lattice → Module.Dual ℂ U
  initial : betti row = e
  invariant : ∀ k, WeightZero.FixedPart d (parts k).b (parts k).z (marked k)
    (loops k) betti

attribute [instance] Pullback.group Pullback.add Pullback.mod Pullback.finite Pullback.action
  Pullback.loop Pullback.move

namespace Pullback
variable (p : Pullback a i x d)

theorem converge : Tendsto (fun k => (p.parts k).b (p.parts k).z) atTop (𝓝 x) := by
  rw [p.embedding.tendsto_nhds_iff,Metric.tendsto_nhds]
  intro ε he
  have h := p.presentation.data.fast.tendsto p.presentation.data.grows
  filter_upwards [h.eventually (gt_mem_nhds he)] with k hk
  exact ((p.parts k).fine _ (p.parts k).start).trans_lt hk

def motion (ht : Transcendental kbar (a x i)) (hx : x ∈ d.chart) (hz : d.defect.Hodge x) :
    Motion d.defect x where
  G := p.G
  V := p.V
  H := p.H
  lattice := p.lattice
  realization := p.realize
  faithful := p.faithful
  row := p.row
  arithmetic := p.presentation.inputs ht ((d.hodge hx).mp hz)
  sheet k := (p.parts k).toSheet p.embedding
  converge := p.converge
  loopGroup := p.loops
  comparison := p.comparison
  fixedPart k h z γ t path inside j := by
    have hseg : ∀ u ≤ t, (p.parts k).b (γ u) ∈ d.chart := by
      intro u hu
      rcases hu.eq_or_lt with rfl | hu
      · exact inside
      · exact path _ hu
    exact congrArg (d.Q j) ((p.invariant k).components p.row p.initial h z γ t hseg j)

end Pullback

/-- Isolated Hodge points in an affine chart. -/
theorem isolated [LocallyCompactSpace X] [RegularSpace X] (a : X → Fin n → ℂ)
    (hx : x ∈ d.chart) (hz : d.first x ≤ LinearMap.ker e)
    (iso : ∀ᶠ y in 𝓝 x, d.first y ≤ LinearMap.ker e → y = x)
    (inputs : ∀ i, Transcendental kbar (a x i) → Nonempty (Pullback a i x d)) :
    ∃ z : Fin n → kbar, liftPoint z = a x := by
  by_contra ht
  obtain ⟨j,hj⟩ := choose_coordinate _ ht
  obtain ⟨p⟩ := inputs j hj
  have h0 := (d.hodge hx).mpr hz
  apply (p.motion hj hx h0).not_isolated hx h0
  filter_upwards [d.op.mem_nhds hx,iso] with y hy h
  exact fun h' => h ((d.hodge hy).mp h')

end TateToHodge.FineMotion
