import TateToHodge.ProjectedLocus
import TateToHodge.FixedCodimension
import TateToHodge.PairCover

/-! # From a spread over the algebraic numbers to the geometric transfer

We use a closed affine embedding of the smooth spread. Its base is
the locus of the chosen generic point. On the universal cover the
tautological section of the space of pairs has locally constant Betti
coordinates. The lift of a path to any pair then supplies the marked
class needed for continuation.
-/
noncomputable section
namespace TateToHodge.Geometry
open TensorProduct MulAction PeriodField Lift Set

variable {p : ℕ} {X : Variety ℂ} {G : Type} [Group G] [MulAction G (B p X)]
    (t : Theory p) (v : t.hodge X)

/-- A smooth compactification obtained from the cover of a subgroup of
finite index. SGA 1 and resolution give the variety, Deligne II gives
the unrestricted Betti image, and polarizable semisimplicity supplies
the compatible complements. -/
structure Compactification (t : Theory p) (X : Variety ℂ)
    {G : Type} [Group G] [MulAction G (B p X)] (H : Subgroup G) where
  Y : Variety ℂ
  model : Model Y
  i : X.hom Y
  invariant : ∀ y, y ∈ LinearMap.range (Variety.pullbackBetti (2*p) i) ↔
    ∀ g ∈ H, g • y = y
  splitting : CompatibleComplements (t.hodge Y).subtype (t.hodge X).subtype
    (Variety.pullbackBetti (2*p) i)

def Compactification.cover {t : Theory p} {H : Subgroup G} (c : Compactification t X H) :
    Lift.Cover t.framework X H where
  Y := c.Y
  model := c.model
  inclusion := c.i
  invariant_cycles := c.invariant
  semisimple := c.splitting

variable {t v}
/-- Standard local system data for a variation on an affine spread.
The chosen CDK component is supplied over the complex numbers. -/
structure Family (t : Theory p) (X : Variety ℂ) (v : t.hodge X) where
  n : ℕ
  x : Fin n → ℂ
  A : Type
  [topA : TopologicalSpace A]
  [connA : PathConnectedSpace A]
  π : A → ↥(locus x)
  regular : Continuous π
  initial : A
  marked : π initial = ⟨x,genericPoint x⟩
  piece : ProjectedLocus.Piece (Subtype.val '' range π)
  slices : piece.Slices
  G : Type
  [group : Group G]
  [action : MulAction G (B p X)]
  U : Type
  [top : TopologicalSpace U]
  [preconnected : PreconnectedSpace U]
  [baire : BaireSpace U]
  proj : U → ↥(locus x)
  cover : IsCoveringMap proj
  base : G → U
  hodge : B p X → Set U
  analytic : ∀ w, Continuation.Equations (hodge w)
  start : π initial = proj (base 1)
  taut : PairCover.Fiber π proj → B p X
  flat : IsLocallyConstant taut
  multiple : ℕ
  nonzero : 0 < multiple
  origin : taut ⟨(initial,base 1),start⟩ = (multiple:ℚ) • v.val
  linear : ∀ u, ∃ S : Submodule ℚ (B p X), ∀ y, u ∈ hodge y ↔ y ∈ S
  pairs : ∀ z, z.val.2 ∈ hodge (taut z)
  changeLift : ∀ u u', proj u = proj u' →
    ∃ g : G, ∀ w, u' ∈ hodge w ↔ u ∈ hodge (g • w)
  monodromy : ∀ g w, base g ∈ hodge w ↔ g • w ∈ t.hodge X
  r : ℕ
  b : B p X ≃ₗ[ℚ] (Fin r → ℚ)
  rational : ∀ g : G, ∀ c : ℚ, ∀ y : B p X, g • (c • y) = c • (g • y)
  integral : ∀ g : G, ∀ y : B p X, (∀ i, ∃ m : ℤ, b y i = m) →
    ∀ j, ∃ m : ℤ, b (g • y) j = m
  form : B p X → ℝ
  invariant : ∀ g : G, ∀ y : B p X, form (g • y) = form y
  positive : Continuation.Positive b (LinearMap.range (t.hodge X).subtype) form
  compactify : ∀ H : Subgroup G, H.FiniteIndex → Compactification t X H

attribute [instance] Family.topA Family.connA Family.group Family.action Family.top Family.preconnected Family.baire

namespace Family
variable (a : Family t X v)

theorem lifted (z : a.A) : ∃ w, a.proj w = a.π z ∧ w ∈ a.hodge v.val := by
  obtain ⟨u,h,e⟩ := PairCover.transport a.regular a.cover a.taut a.flat a.start z
  refine ⟨u,h.symm,?_⟩
  have hh : u ∈ a.hodge (a.taut ⟨(z,u),h⟩) := a.pairs _
  rw [e,a.origin] at hh
  obtain ⟨S,hS⟩ := a.linear u
  have hN : (a.multiple:ℚ) ≠ 0 := by exact_mod_cast a.nonzero.ne'
  exact (hS _).mpr ((S.smul_mem_iff hN).mp ((hS _).mp hh))

def marking : Continuation.Marking a.G v.val (LinearMap.range (t.hodge X).subtype)
    (range a.π) where
  U := a.U
  base := a.base
  proj := a.proj
  locus := a.hodge
  holomorphic := a.analytic
  transport u hu := by
    obtain ⟨z,hz⟩ := hu
    obtain ⟨w,hw,h⟩ := a.lifted z
    obtain ⟨g,hg⟩ := a.changeLift u w (hz.symm.trans hw.symm)
    exact ⟨⟨g • v.val,g,rfl⟩,(hg _).mp h⟩
  monodromy g w := by rw [a.monodromy,Submodule.range_subtype]; rfl

def family : Lift.LocalFamily t.framework X v a.G where
  base := ↥(locus a.x)
  point := ⟨a.x,genericPoint a.x⟩
  affine := ⟨a.n,Subtype.val,Subtype.val_injective⟩
  generic f hf y := y.property f (RingHom.mem_ker.mpr hf)
  image := range a.π
  through_point := ⟨a.initial,a.marked⟩
  marking := a.marking
  n := a.r
  coord := a.b.toLinearMap
  faithful := a.b.injective
  scalar := a.rational
  integral := a.integral
  form := a.form
  invariant := a.invariant
  positive := a.positive
  compactification H h := (a.compactify H h).cover

def affine : Transfer.Affine a.family.affine a.family.image :=
  ProjectedLocus.Piece.affine a.piece a.slices

theorem full : Function.Surjective a.π := by
  have he := a.family.affine.eq_univ a.family.generic (Transfer.branch a.affine)
    a.family.through_point
  exact Set.range_eq_univ.mp he

theorem finite : (stabilizer a.G v.val).FiniteIndex :=
  finite_stabilizer_index t.framework X v ⟨a.family,Transfer.branch a.affine⟩

end Family

namespace Theory
variable (t : Theory p)

def Families : Prop := ∀ (X : Variety ℂ) (v : t.hodge X), Nonempty (Family t X v)

theorem families (hf : t.Families) : Transfer.Families t.framework := by
  intro X v
  obtain ⟨a⟩ := hf X v
  exact ⟨a.G,a.group,a.action,a.family,⟨a.affine⟩⟩

/-- SGA 1, IX 6.1 for the component fields, followed by the constant
pullback. Only the ordinary (A1) and (A2) inputs for this action occur. -/
structure ConstantSpread (M : Model X) (v : B p X) {n : ℕ}
    (C : MatrixPeriods.GroupOf n) (u : ℂ) where
  D : ℕ → IntermediateField M.E Ω
  degree : ∀ i, FiniteDimensional M.E (D i)
  P : ℕ → Type
  [group : ∀ i, Group (P i)]
  map : ∀ i, P i →* (D i).fixingSubgroup
  sga : ∀ i, Function.Surjective (map i)
  presentation : letI := t.action M
                 MarkedFlags.Presentation Dyadic
                   (fun i => ((D i).fixingSubgroup.subtype.comp (map i)).range)
                   (scalar p X v) (MarkedFlags.eval ((1:ℂ) ⊗ₜ[ℚ] v))
                   (t.F X p).dualAnnihilator (fun _ : Unit => u) () C

def InLattice {r : ℕ} (b : B p X ≃ₗ[ℚ] (Fin r → ℚ)) (v : B p X) : Prop :=
  ∀ i, ∃ z : ℤ, b v i = z

theorem integral_multiple {r : ℕ} (b : B p X ≃ₗ[ℚ] (Fin r → ℚ)) (v : B p X) :
    ∃ N : ℕ, 0 < N ∧ InLattice b ((N:ℚ) • v) := by
  obtain ⟨N,hN,hi⟩ := Continuation.denominators (b v)
  exact ⟨N,hN,by simpa only [InLattice,map_smul,Pi.smul_apply,smul_eq_mul] using hi⟩

/-- The lattice and comparison frame precede the choice of class. The
geometric system is used only with integral, possibly zero, classes. -/
def ConstantSystems : Prop :=
  ∀ {X : Variety ℂ} (M : Model X), ∃ (r : ℕ) (b : B p X ≃ₗ[ℚ] (Fin r → ℚ))
    (n : ℕ) (C : MatrixPeriods.GroupOf n),
    ∀ (v : B p X), InLattice b v → ∀ (u : ℂ),
      Transcendental (periodField (MatrixPeriods.entries C)) u →
      Nonempty (t.ConstantSpread M v C u)

theorem scalar_multiple (N : ℕ) (v : B p X) :
    scalar p X ((N:ℚ) • v) = (N:Dyadic) • scalar p X v := by
  rw [map_smul,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul]

theorem constants (hc : t.ConstantSystems) : t.Constants := by
  intro X M v
  letI := t.action M
  obtain ⟨r,b,n,C,present⟩ := hc M
  obtain ⟨N,hN,hi⟩ := integral_multiple b v.val
  obtain ⟨u,hu,ht⟩ := GenericFrame.constant_coordinate C
  obtain ⟨a⟩ := present _ hi u hu
  letI := a.group
  have hv : (N:ℚ) • v.val ∈ t.hodge X := (t.hodge X).smul_mem _ v.property
  refine ⟨{ D := a.D
            degree := a.degree
            P := a.P
            map := a.map
            onto := a.sga
            G := M.Γ
            rho := fun i => (a.D i).fixingSubgroup.subtype.comp (a.map i)
            factor := fun _ _ _ => rfl
            multiplier := (N:Dyadic)
            nonzero := by exact_mod_cast hN.ne'
            linear := fun g => (t.rho M g).map_smul _ _
            data := ?_ }⟩
  rw [← scalar_multiple]
  exact a.presentation.inputs ht (MarkedFlags.dual (t.F X p) _ hv)

end Theory
end TateToHodge.Geometry
