import TateToHodge.SliceApplication

/-! # Restricting the geometric application to algebraic fibers

A component above the comparison graph is already contained in
the ground-field locus of the marked point. All equations of a
ground-field slice therefore hold identically on it. We transport the
fixed part, marking, submersive sheet and error bound to this slice.
-/
noncomputable section
namespace TateToHodge
open Module Set Filter Topology PeriodField

namespace WeightZero.FixedPart
variable {X Y Z U V Γ : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [AddCommGroup U] [Module ℂ U] [Group Γ] [MulAction Γ V]
    {e : Dual ℂ U} {d : Mark X U e} {b : Z → X} {z : Z} {hz : b z ∈ d.chart}
    {betti : V → Dual ℂ U}

def pull (a : FixedPart d b z hz Γ betti)
    (i : Y → X) (hi : Continuous i) (f : Z → Y) (hf : i ∘ f = b) :
    FixedPart (d.pull i hi) f z (show f z ∈ (d.pull i hi).chart from
      (show (i ∘ f) z ∈ d.chart by rwa [hf])) Γ betti := by
  subst b
  exact { I := a.I
          project := a.project
          inc := a.inc
          image := a.image
          flat := a.flat
          hodge := a.hodge }

end WeightZero.FixedPart

namespace ProjectedLocus.Piece
open SliceDescent FineMotion
variable {n : ℕ} {Y : Set (Fin n → ℂ)} {a : Piece Y} (d : a.Branch)

def focus (x : a.ambient) (h : x ∈ d.d.chart) : Mon.Focus (Fin n) a.ambient where
  a := Subtype.val
  embedding := IsEmbedding.subtypeVal
  x := x
  neighbourhood := d.d.chart
  openSet := d.d.op
  inside := h

/-- Geometric compatibility at an arbitrary point of a marked chart,
before taking a fiber over a tuple of algebraic numbers. -/
def Compatible (L : Mon.Systems) : Prop :=
  ∀ x (h : x ∈ d.d.chart), Nonempty (Mon.Geometric L (focus d x h) d.d)

variable {u : a.disk} {b : Fin a.m → kbar} {h : liftPoint b = u.val}

theorem all_equations (h : liftPoint b = u.val) {y : a.ambient}
    (hy : y.val ∈ locus (a.point u)) : y.val ∈ a.slice b :=
  ⟨y.property.1,fun p hp => hy p (RingHom.mem_ker.mpr ((a.center u b h).property.2 p hp))⟩

variable {i : Fin n}
    (p : Pullback (fun x : a.ambient => x.val) i (a.atPoint u) d.d)
    (hp : ∀ k z, ((p.parts k).b z).val ∈ locus (a.point u))

def intoSlice (h : liftPoint b = u.val)
    (hp : ∀ k z, ((p.parts k).b z).val ∈ locus (a.point u))
    (k) (z : (p.parts k).Z) : a.slice b :=
  ⟨_,all_equations h (hp k z)⟩

theorem overSlice (h : liftPoint b = u.val)
    (hp : ∀ k z, ((p.parts k).b z).val ∈ locus (a.point u)) (k) :
    a.embed b ∘ intoSlice d p h hp k = (p.parts k).b := by
  funext z
  exact Subtype.ext rfl

def component (h : liftPoint b = u.val)
    (hp : ∀ k z, ((p.parts k).b z).val ∈ locus (a.point u)) (k) :
    Component (fun x : a.slice b => x.val) i (a.center u b h) (p.presentation.data.err k) where
  Z := (p.parts k).Z
  b := intoSlice d p h hp k
  cont := (continuous_subtype_val.comp (p.parts k).cont).subtype_mk _
  sheet := (p.parts k).sheet
  z := (p.parts k).z
  start := (p.parts k).start
  fine := (p.parts k).fine
  radius := (p.parts k).radius
  positive := (p.parts k).positive
  localSection := (p.parts k).localSection
  lift := (p.parts k).lift
  chevall := (p.parts k).chevall

def restrict (h : liftPoint b = u.val)
    (hp : ∀ k z, ((p.parts k).b z).val ∈ locus (a.point u)) :
    Pullback (fun x : a.slice b => x.val) i (a.center u b h) (d.restriction b) where
  embedding := IsEmbedding.subtypeVal
  G := p.G
  V := p.V
  H := p.H
  lattice := p.lattice
  realize := p.realize
  faithful := p.faithful
  row := p.row
  size := p.size
  C := p.C
  presentation := p.presentation
  parts k := component d p h hp k
  marked := p.marked
  loops := p.loops
  comparison := p.comparison
  betti := p.betti
  initial := p.initial
  invariant k := (p.invariant k).pull (a.embed b) (a.continuous_embed b)
    (intoSlice d p h hp k) (overSlice d p h hp k)

def slices {L : Mon.Systems} (ar : Mon.Arithmetic L) (dd : Compatible d L) : a.Slices where
  branch := d
  sheets u b h i hi := by
    obtain ⟨s⟩ := dd (a.atPoint u) (d.inside u)
    obtain ⟨p,hp⟩ := s.pullback ar i hi
    exact ⟨restrict d p h hp⟩

end ProjectedLocus.Piece
end TateToHodge
