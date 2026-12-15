import TateToHodge.MonInputs
import TateToHodge.ProjectedLocus

/-! # Application to an arbitrary smooth marked restriction

The input is the integral comparison on the original variation and
Deligne's fixed part for geometric pullbacks. No existence of sheets,
packets, arithmetic orbit estimates or isolated Hodge points is part of
these geometric data.
-/
noncomputable section
namespace TateToHodge.Mon
open Augment Module GenericFrame PeriodField Filter Topology Set

variable {X G Y U : Type} [TopologicalSpace X] [Group G] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup Y] [Module ℚ_[2] Y] [MulAction G Y] {n : ℕ}
    {t : Focus (Fin n) X} {f : Frame G Y U} {L : Systems}
    {e : Dual ℂ U} {d : WeightZero.Mark X U e}

namespace Frame
variable (f)

abbrev Lattice := Fin f.r → ℤ

def realize (l : f.Lattice) : Y := f.dy.basis.symm (fun j => (l j : ℚ_[2]))

theorem faithful : Function.Injective f.realize := by
  intro l m he
  have h := f.dy.basis.symm.injective he
  funext j
  exact_mod_cast (show (l j : ℚ_[2]) = m j from congrFun h j)

def betti (l : f.Lattice) : Dual ℂ U := ∑ i, (l i : ℂ) • f.b.coord i

theorem coordinates (l : f.Lattice) (i : Fin f.r) : f.betti l (f.b i) = l i := by
  simp [betti,Finsupp.single_apply]

theorem row (l : f.Lattice) (hl : f.betti l = e) :
    Nonempty (f.Integral e (f.realize l)) := by
  refine ⟨⟨l,?_,?_⟩⟩
  · rw [← hl]; exact f.coordinates l
  · intro j; simp [realize]

end Frame

/-- A geometric pullback of the local system, with the integral
comparison map from the Betti loops and Deligne's constant fixed part
for the whole invariant space. The basepoint fixes the marking and
both monodromy representations. -/
structure Fixed (d : WeightZero.Mark X U e) (f : Frame G Y U)
    {B : Base t f} (s : Sequence G) (k : ℕ) (Z : Component t f B) (z : Z.Z) where
  Γ : Type
  [group : Group Γ]
  [act : MulAction Γ f.Lattice]
  map : Γ →* s.π k
  compatible : ∀ g l, f.realize (g • l) = s.hom k (map g) • f.realize l
  part : ∀ (hz : Z.b z ∈ d.chart), WeightZero.FixedPart d Z.b z hz Γ f.betti

attribute [instance] Fixed.group Fixed.act

structure Geometric (L : Systems) (t : Focus (Fin n) X) (d : WeightZero.Mark X U e) where
  G : Type
  Y : Type
  [group : Group G]
  [add : AddCommGroup Y]
  [mod : Module ℚ_[2] Y]
  [action : MulAction G Y]
  f : Frame G Y U
  flag : f.P = d.first t.x
  marked : t.neighbourhood ⊆ d.chart
  integral : ∀ j, ∃ z : ℤ, e (f.b j) = (z:ℂ)
  family : L.Present t f
  fixed : ∀ B s k Z z, L.Realizes family B s k Z z → Fixed d f s k Z z

attribute [instance] Geometric.group Geometric.add Geometric.mod Geometric.action

namespace Sheet
variable {B : Base t f} {s : Sequence G} {k : ℕ} {D : Component t f B}
  {i : Fin n} (p : Sheet i s k D)

def projected : FineMotion.Component t.a i t.x (s.err k) where
  Z := D.Z
  b := D.b
  cont := D.continuous
  sheet := p.S
  z := p.z
  start := p.start
  fine := fun z h => p.small z h
  radius := p.sectionOn.choose
  positive := p.sectionOn.choose_spec.1
  localSection := p.sectionOn.choose_spec.2.choose
  lift := p.sectionOn.choose_spec.2.choose_spec
  chevall := D.chevall _

end Sheet

namespace Geometric
variable (c : Geometric L t d)

theorem integral_row : ∃ l : c.f.Lattice, c.f.betti l = e := by
  choose l hl using c.integral
  exact ⟨l,c.f.b.ext fun j => (c.f.coordinates l j).trans (hl j).symm⟩

include c in
theorem pullback (ar : Arithmetic L) (i : Fin n) (ht : Transcendental kbar (t.a t.x i)) :
    ∃ p : FineMotion.Pullback t.a i t.x d, ∀ k z,
      t.a ((p.parts k).b z) ∈ PeriodField.locus (t.a t.x) := by
  obtain ⟨l,hl⟩ := c.integral_row
  obtain ⟨u⟩ := c.f.row l hl
  obtain ⟨A,⟨laws⟩⟩ := prepare ar c.family i ht u
  let a (k) := c.fixed A.B A.s k (A.D k) (A.sheets k).z (A.geometric k)
  letI : FiniteDimensional ℚ_[2] c.Y := Module.Finite.equiv c.f.dy.basis.symm
  let P : MarkedFlags.Presentation ℚ_[2] A.s.H (c.f.realize l) e
      (d.first t.x) (t.a t.x) i c.f.C :=
    { laws.presentation with
      flag := fun x => by rw [← c.flag]; exact (laws.presentation).flag x }
  refine ⟨{ embedding := t.embedding
            G := c.G
            V := c.Y
            H := A.s.H
            lattice := c.f.Lattice
            realize := c.f.realize
            faithful := c.f.faithful
            row := l
            size := c.f.r+1
            C := c.f.C
            presentation := P
            parts := fun k => (A.sheets k).projected
            marked := fun k => c.marked (A.sheets k).near
            loops := fun k => (a k).Γ
            loop := fun k => (a k).group
            move := fun k => (a k).act
            comparison := ?_
            betti := c.f.betti
            initial := hl
            invariant := fun k => (a k).part _ },?_⟩
  · intro k g
    exact ⟨_,⟨(a k).map g,rfl⟩,(a k).compatible g l⟩
  · intro k z
    change t.a ((A.D k).b z) ∈ _
    rw [(A.D k).projection]
    exact A.B.in_locus _

end Geometric
end TateToHodge.Mon
