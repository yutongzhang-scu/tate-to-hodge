import TateToHodge.CompatibleSystems

/-! # (A1) and (A2) on compatible regular one-step flags

The common spreading is chosen for a general regular, transverse flag
and a Hodge comparison at a legal twist. The geometric comparison at
the central point, the rows, and the finite quotient instructions are
subsequent arguments of the flag calculus.
-/
noncomputable section
namespace TateToHodge.Mon
open Augment Module GenericFrame PeriodField Filter Topology WireComparison

variable {ι X G Y U : Type} [TopologicalSpace X] [Group G] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup Y] [Module ℚ_[2] Y] [MulAction G Y]
    {t : Focus ι X} {f : Frame G Y U} {i : ι} {F : Subbundle t f}
    {L : Systems} {a : L.Present t f}

def level (d : ℕ) (j : Fin (2*d+1)) : ℤ := (j.val:ℤ) - d

/-- The projection coordinates used to measure flag displacements.
A common local marking identifies the varying fibers with W. -/
structure Germ (B : Base t f) (F : Subbundle t f) where
  comparison : B.base.locus → MatrixPeriods.GroupOf (f.r+1)
  atPoint : comparison B.start = f.C
  G : B.base.locus → ℤ → Submodule ℂ (W f.r)
  hodge : G B.start = f.hodge.Fplus
  variation : Variation B.base f.r f.hodge.depth
  active : ∀ᶠ z in 𝓝 B.start,
    variation.active z.val = MovingKernel.proj
      ((F (B.graph z)).comap (transform f.BasisW (comparison z)).toLinearMap)
  dormant : ∀ᶠ z in 𝓝 B.start, ∀ j,
    variation.dormant z.val j = MovingKernel.proj (G z (level f.hodge.depth j))

/-- (A1) on the fixed spreading. All maps to the original family are
over the specified graph. -/
structure Approximation (a : L.Present t f) (i : ι) where
  B : Base t f
  s : Sequence G
  D : ∀ _k : ℕ, Component t f B
  sheets : ∀ k, Sheet i s k (D k)
  geometric : ∀ k, L.Realizes a B s k (D k) (sheets k).z
  returns : s.Returns B.base f.dy

namespace Approximation
variable (A : Approximation a i)

theorem coord (h : Transcendental kbar (t.a t.x i)) :
    Transcendental kbar (evaluation A.B.base.x (A.B.poly (.inl i))) := by rwa [A.B.coord]

theorem lift (h : Transcendental kbar (evaluation A.B.base.x (A.B.poly (.inl i)))) :
    Transcendental kbar (t.a t.x i) := by rwa [A.B.coord] at h

end Approximation

/-- (A2) in the special case of an arbitrary regular one-step active
flag and the Hodge flag on a weight-zero system. The orbit law and
state laws refer to the group of the same geometric component. -/
structure Comparison (A : Approximation a i) (F : Subbundle t f) {e : Dual ℂ U} {v : Y}
    (u : f.Integral e v) where
  germ : Germ A.B F
  bound : ℕ → ℕ → ℝ
  span : A.s.Estimate f.dy f.hodge (u.z,1)
  calculus : Transcendental kbar (t.a t.x i) →
    SplitEquation (fun z : A.B.base.locus => z.val) (F ∘ A.B.graph) →
    Transverse (fun z => step (F (A.B.graph z))) →
    germ.variation.active A.B.base.x = MovingKernel.proj (LinearMap.ker (Row.eval f.b e)) →
    (∀ j, germ.variation.dormant A.B.base.x j =
      MovingKernel.proj (f.hodge.Fplus (level f.hodge.depth j))) →
    (A.s.data u f.hodge span germ.variation bound).A2
      (Sequence.returnData u f.hodge span germ.variation bound A.returns)

/-- Joint external input, including the common-spread convention.
The quantified flags are on the original comparison graph. A single
integral test row is fixed before the sequence, so finitely many small
scales in [Mon, 6.1] can be omitted for that row. -/
def Arithmetic (L : Systems) : Prop :=
  ∀ {ι X G Y U : Type} [Fintype ι] [TopologicalSpace X] [Group G]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup Y] [Module ℚ_[2] Y] [MulAction G Y]
    {t : Focus ι X} {f : Frame G Y U} (a : L.Present t f) (i : ι)
    {e : Dual ℂ U} {v : Y} (u : f.Integral e v)
    (F : Subbundle t f), Eligible i F → ∃ A : Approximation a i, Nonempty (Comparison A F u)

namespace Comparison
variable {A : Approximation a i} {e : Dual ℂ U} {v : Y} {u : f.Integral e v}
    (c : Comparison A F u)

theorem to_dormant (j) :
    c.germ.variation.dormant A.B.base.x j =
      MovingKernel.proj (f.hodge.Fplus (level f.hodge.depth j)) := by
  have ht := c.germ.dormant.self_of_nhds j
  rw [c.germ.hodge] at ht
  exact ht

theorem to_active (e : Dual ℂ U)
    (h : (step (F (A.B.graph A.B.start)) 1).comap (transform f.BasisW f.C).toLinearMap =
      LinearMap.ker (Row.eval f.b e)) :
    c.germ.variation.active A.B.base.x = MovingKernel.proj (LinearMap.ker (Row.eval f.b e)) := by
  have ht := c.germ.active.self_of_nhds
  rw [c.germ.atPoint] at ht
  rw [show ∀ P : Submodule ℂ (Fin (f.r+1) → ℂ), step P 1 = P by intro P; simp [step]] at h
  rw [h] at ht
  exact ht

def presentation (c : Comparison A (f.flag t e) u) :
    MarkedFlags.Presentation ℚ_[2] A.s.H v e f.P (t.a t.x) i f.C where
  data := A.s.data u f.hodge c.span c.germ.variation c.bound
  mark := mark f.b
  row := fun _ => rfl
  flag := f.hodge.first
  baseMap := A.B.graph
  marked := A.B.initial
  dimension := dimension _
  coordinates := A.B.poly
  regular := A.B.regular
  returns := fun _ => Sequence.returnData u f.hodge c.span c.germ.variation c.bound A.returns
  compare ht hr hg he := c.calculus (A.lift ht) hr hg (c.to_active e he) c.to_dormant

end Comparison

/-- Apply both external inputs to a row. There is no Hodge hypothesis
on the row in this construction. -/
theorem prepare [Fintype ι] (ar : Arithmetic L) (a : L.Present t f) (i : ι)
    (ht : Transcendental kbar (t.a t.x i)) {e : Dual ℂ U} {v : Y} (u : f.Integral e v) :
    ∃ A : Approximation a i, Nonempty (Comparison A (f.flag t e) u) :=
  ar a i u (f.flag t e) (f.admissible t i ht u)

end TateToHodge.Mon
