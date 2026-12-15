import TateToHodge.MonodromySeries

/-! # Sites for the external theorems of Section 2

A geometric system is specified before choosing a class. The family
and its smooth pullbacks are indexed by a collection of compatible
presentations. This lets the geometric theorems and the two arithmetic
inputs refer to the very same family and the same components.
-/
noncomputable section
namespace TateToHodge.Mon
open Augment MatrixPeriods PeriodField GenericFrame Module Filter Topology Set

variable {ι X G Y U : Type} [TopologicalSpace X] [Group G] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup Y] [Module ℚ_[2] Y] [MulAction G Y]

/-- A marked chart and an analytic neighbourhood on which the Betti
trivialization is fixed. -/
structure Focus (ι X : Type) [TopologicalSpace X] where
  a : X → ι → ℂ
  embedding : IsEmbedding a
  x : X
  neighbourhood : Set X
  openSet : IsOpen neighbourhood
  inside : x ∈ neighbourhood

/-- Markings of the dual and of its integral dyadic dual at one fiber.
Neither a distinguished row nor a conjectural fixed space is included. -/
structure Frame (G Y U : Type) [Group G] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup Y] [Module ℚ_[2] Y] [MulAction G Y] where
  r : ℕ
  b : Basis (Fin r) ℂ U
  hodge : Hodge b
  dy : Etale r G Y
  matrix : GroupOf r

namespace Frame
variable (f : Frame G Y U)
def C := Augment.unit f.matrix
abbrev Integral (e : Dual ℂ U) (v : Y) := Row f.b f.dy e v
abbrev BasisW := (Row.bettiBasis f.r).reindex (finCongr (dimension f.r))
def P := f.hodge.F 1

theorem comparison_basis : f.BasisW = bW f.r := by
  apply Basis.repr_injective
  ext x j
  simp only [BasisW,Row.bettiBasis,Basis.repr_reindex_apply,Equiv.symm_symm,Equiv.apply_symm_apply]

def twistOK : Prop :=
  ∀ j, Twist f.hodge.Fplus f.hodge.depth j ≠ Twist f.hodge.Fplus f.hodge.depth (j+1) →
    0 ≤ j ∧ j ≤ 2*(f.hodge.depth:ℤ)

theorem indices : f.twistOK := fun _ => twist_indices f.hodge.range

end Frame

variable (t : Focus ι X) (f : Frame G Y U)
abbrev Graph := locus (point (t.a t.x) f.C)
abbrev Base := Chart (t.a t.x) f.C

/-- Realized geometric component over the fixed spreading. Its group,
map into the arithmetic group and coordinates all precede the selection
of a finite marking. Constructibility is only used for images in A¹. -/
structure Component (t : Focus ι X) (f : Frame G Y U) (B : Base t f) where
  Z : Type
  [top : TopologicalSpace Z]
  [connected : PathConnectedSpace Z]
  lift : Z → B.base.locus
  b : Z → X
  continuous : Continuous b
  projection : ∀ z, t.a (b z) = B.down (lift z)
  chevall : ∀ j, (Set.range fun z => t.a (b z) j).Finite ∨
    (Set.range fun z => t.a (b z) j)ᶜ.Finite

attribute [instance] Component.top Component.connected

/-- Geometric types are abstract indices for compatible presentations
and for smooth geometrically integral pullbacks with chosen basepoint. Their realizations are
exposed in the parameters. No arithmetic theorem is part of this type. -/
structure Systems where
  Present : ∀ {ι X G Y U : Type} [TopologicalSpace X] [Group G] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup Y] [Module ℚ_[2] Y] [MulAction G Y], Focus ι X → Frame G Y U → Type 1
  Realizes : ∀ {ι X G Y U : Type} [TopologicalSpace X] [Group G] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup Y] [Module ℚ_[2] Y] [MulAction G Y]
    {t : Focus ι X} {f : Frame G Y U}, Present t f → ∀ (B : Base t f) (_s : Sequence G)
    (_k : ℕ) (Z : Component t f B), Z.Z → Prop

variable {t f} {B : Base t f} (i : ι) (s : Sequence G) (k : ℕ)

/-- (A1), the analytic sheet over the chosen marked neighbourhood.
Submersivity is recorded as openness at its marked point. -/
structure Sheet (i : ι) (s : Sequence G) (k : ℕ) (D : Component t f B) where
  S : Set D.Z
  z : D.Z
  start : z ∈ S
  near : D.b z ∈ t.neighbourhood
  fine : ∀ p ∈ S, dist (D.lift p).val B.base.x ≤ s.err k
  submersive : (fun p => (D.lift p).val (B.idx (.inl i))) '' S ∈
    𝓝 ((D.lift z).val (B.idx (.inl i)))

namespace Sheet
variable {i s k} {D : Component t f B} (p : Sheet i s k D)

theorem small (z : D.Z) (hz : z ∈ p.S) [Fintype ι] :
    dist (t.a (D.b z)) (t.a t.x) ≤ s.err k := by
  rw [D.projection]
  exact (B.distance _).trans (p.fine z hz)

theorem open_image :
    (fun z => t.a (D.b z) i) '' p.S ∈ 𝓝 (t.a (D.b p.z) i) := by
  simp only [D.projection]
  exact p.submersive

theorem sectionOn :
    ∃ r : ℝ, 0 < r ∧ ∃ l : ℂ → D.Z, ∀ w ∈ Metric.ball (t.a (D.b p.z) i) r,
      l w ∈ p.S ∧ t.a (D.b (l w)) i = w := by
  classical
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp p.open_image
  have ex (w : ℂ) : ∃ z : D.Z, w ∈ Metric.ball (t.a (D.b p.z) i) r →
      z ∈ p.S ∧ t.a (D.b z) i = w := by
    by_cases hw : w ∈ Metric.ball (t.a (D.b p.z) i) r
    · obtain ⟨z,hz,he⟩ := h hw
      exact ⟨z,fun _ => ⟨hz,he⟩⟩
    · exact ⟨p.z,fun g => (hw g).elim⟩
  choose l hl using ex
  exact ⟨r,hr,l,hl⟩

end Sheet

abbrev Subbundle (t : Focus ι X) (f : Frame G Y U) :=
  ↥(Graph t f) → Submodule ℂ (Fin (f.r+1) → ℂ)

/-- Eligibility for the simultaneous spreading, before an arithmetic
image or a depth parameter has been selected. -/
structure Eligible (i : ι) (F : Subbundle t f) : Prop where
  generic : point (t.a t.x) f.C ∈ Graph t f
  coordinate : Transcendental kbar (point (t.a t.x) f.C (.inl i))
  regular : SplitEquation Subtype.val F
  horizontal : Transverse (fun z => step (F z))
  twist : f.twistOK

namespace Frame
variable (f) (t)
def flag (e : Dual ℂ U) : Subbundle t f :=
  firstStep (t.a t.x) f.C f.BasisW (Row.eval f.b e)

theorem admissible (i : ι) (ht : Transcendental kbar (t.a t.x i))
    {e : Dual ℂ U} {v : Y} (u : f.Integral e v) : Eligible i (f.flag t e) := by
  refine ⟨genericPoint _,ht,?_,oneStep _,f.indices⟩
  apply split_graph
  · intro he
    have h := LinearMap.congr_fun he ((mark f.b).symm (0,1))
    simp [Row.eval,TateToHodge.Graph.normalizedRow] at h
  · intro j
    rw [BasisW,Basis.reindex_apply]
    obtain ⟨z,hz,_⟩ := u.integral ((finCongr (dimension f.r)).symm j)
    exact ⟨z,hz⟩

end Frame
end TateToHodge.Mon
