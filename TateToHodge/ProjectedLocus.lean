import TateToHodge.FineMotion
import TateToHodge.Transfer

/-! # Descent of a projected Hodge component

CDK gives the component over C. On its smooth, separated local
branch use a coordinate projection with invertible differential. An
open subset of each regular fiber is the slice. Its equations have
coefficients in the ground field when the parameters do.
-/
noncomputable section
namespace TateToHodge.ProjectedLocus
open Set Filter Topology SliceDescent HodgePoint PolynomialDescent MvPolynomial

variable {n m : ℕ} {Y : Set (Fin n → ℂ)}

theorem closed {S : Set (MvPolynomial (Fin n) ℂ)}
    (he : ∀ y, y ∈ Y ↔ ∀ f ∈ S, eval y f = 0) :
    AffineDescent.ZariskiClosedPoints Y := by
  intro x hx
  apply (he x).mpr
  intro f hf
  let g : PolynomialPieceOver ℂ n f.totalDegree :=
    ⟨f,(mem_restrictTotalDegree _ _ _).mpr le_rfl⟩
  apply hx f.totalDegree g
  apply (Submodule.mem_iInf _).mpr
  intro y
  exact LinearMap.mem_ker.mpr ((he _).mp y.property f hf)

/-- Actual equations for an affine slice over the algebraic numbers. -/
def equationsOfSlice (I : Set (PeriodField.Poly (Fin n))) (j : Fin m → Fin n)
    (b : Fin m → kbar) : Set (PeriodField.Poly (Fin n)) :=
  I ∪ range (fun i => X (j i) - C (b i))

theorem slice_eq (I : Set (PeriodField.Poly (Fin n))) (j : Fin m → Fin n)
    (b : Fin m → kbar) (x : Fin n → ℂ) :
    (∀ f ∈ equationsOfSlice I j b, PeriodField.evaluation x f = 0) ↔
      (∀ f ∈ I, PeriodField.evaluation x f = 0) ∧ x ∘ j = liftPoint b := by
  constructor
  · intro h
    refine ⟨fun f hf => h f (Or.inl hf),?_⟩
    funext i
    have hi := h _ (Or.inr ⟨i,rfl⟩)
    rw [map_sub,aeval_X,aeval_C,sub_eq_zero] at hi
    exact hi
  · rintro ⟨h,he⟩ f (hf | ⟨i,rfl⟩)
    · exact h f hf
    · rw [map_sub,aeval_X,aeval_C,sub_eq_zero]
      exact congrFun he i

/-- The image of the selected CDK component and its regular local branch.
The domain of the slice may be shrunk to its smooth locus. -/
structure Piece (Y : Set (Fin n → ℂ)) where
  equations : Set (MvPolynomial (Fin n) ℂ)
  cdk : ∀ y, y ∈ Y ↔ ∀ f ∈ equations, eval y f = 0
  smooth : Set (Fin n → ℂ)
  connected : IsPreconnected smooth
  dense : Y ⊆ closure smooth
  atlas : Ground.Atlas smooth
  regular : ∀ (p : MvPolynomial (Fin n) ℂ) x,
    AnalyticOnNhd ℂ (fun z => eval (atlas.map x z).val p) (atlas.domain x)
  m : ℕ
  j : Fin m → Fin n
  disk : Set (Fin m → ℂ)
  op : IsOpen disk
  point : disk → Fin n → ℂ
  inverse : ∀ u, point u ∘ j = u.val
  continuous : Continuous point
  lands : ∀ u, point u ∈ Y
  patch : ∃ x : smooth, ∀ᶠ y in 𝓝 x, y.val ∈ range point
  base : Set (PeriodField.Poly (Fin n))
  onBase : ∀ u, ∀ f ∈ base, PeriodField.evaluation (point u) f = 0
  regularOpen : Set (Fin n → ℂ)
  openLocus : IsOpen regularOpen
  rank : ∀ u, point u ∈ regularOpen

namespace Piece
variable (a : Piece Y)

def slice (b : Fin a.m → kbar) := a.regularOpen ∩
  {x : Fin n → ℂ | ∀ f ∈ equationsOfSlice a.base a.j b, PeriodField.evaluation x f = 0}

theorem localClosed (b : Fin a.m → kbar) : IsLocallyClosed (a.slice b) := by
  refine ⟨a.regularOpen,_,a.openLocus,?_,rfl⟩
  simp only [setOf_forall]
  refine isClosed_iInter fun f => isClosed_iInter fun _ => isClosed_eq ?_ continuous_const
  have he : (fun x : Fin n → ℂ => PeriodField.evaluation x f) =
      (fun x : Fin n → ℂ => eval x (MvPolynomial.map (algebraMap kbar ℂ) f)) := by
    funext x
    exact (aeval_map_algebraMap ℂ x f).symm.trans (by simp [MvPolynomial.aeval_def])
  rw [he]
  exact MvPolynomial.continuous_eval _

def center (u : a.disk) (b : Fin a.m → kbar) (h : liftPoint b = u.val) : a.slice b :=
  ⟨a.point u,a.rank u,(slice_eq _ _ _ _).mpr ⟨a.onBase u,(a.inverse u).trans h.symm⟩⟩

/-- A single marked chart on the smooth open of the base, with the
selected branch isolated from the other local branches. All geometric
restrictions use the projectors and polarization of this chart. -/
abbrev ambient := {x : Fin n → ℂ | x ∈ a.regularOpen ∧
  ∀ f ∈ a.base, PeriodField.evaluation x f = 0}

def embed (b : Fin a.m → kbar) (x : a.slice b) : a.ambient :=
  ⟨x.val,x.property.1,((slice_eq _ _ _ _).mp x.property.2).1⟩

theorem continuous_embed (b : Fin a.m → kbar) : Continuous (a.embed b) :=
  continuous_subtype_val.subtype_mk _

def atPoint (u : a.disk) : a.ambient := ⟨a.point u,a.rank u,a.onBase u⟩

structure Branch where
  U : Type
  [add : AddCommGroup U]
  [mod : Module ℂ U]
  e : U →ₗ[ℂ] ℂ
  d : WeightZero.Mark a.ambient U e
  inside : ∀ u, a.atPoint u ∈ d.chart
  hodge : ∀ u, d.first (a.atPoint u) ≤ LinearMap.ker e
  localGerm : ∀ u, ∀ᶠ x in 𝓝 (a.atPoint u), d.first x ≤ LinearMap.ker e →
    x.val ∈ range a.point

attribute [instance] Branch.add Branch.mod

variable {a}
namespace Branch
variable (p : a.Branch)

def restriction (b : Fin a.m → kbar) := p.d.pull (a.embed b) (a.continuous_embed b)

theorem germ (u : a.disk) (b : Fin a.m → kbar) (h : liftPoint b = u.val) :
    ∀ᶠ x in 𝓝 (a.center u b h), (p.restriction b).defect.Hodge x → x.val ∈ range a.point := by
  have hc : Filter.Tendsto (a.embed b) (𝓝 (a.center u b h)) (𝓝 (a.atPoint u)) :=
    (a.continuous_embed b).continuousAt
  filter_upwards [hc.eventually (p.localGerm u),
    hc.eventually (p.d.op.mem_nhds (p.inside u))] with x hx hi
  exact fun h' => hx ((p.d.restricted _ (a.continuous_embed b) hi).mp h')

theorem center_hodge (u : a.disk) (b : Fin a.m → kbar) (h : liftPoint b = u.val) :
    (p.restriction b).defect.Hodge (a.center u b h) :=
  (p.d.restricted (a.embed b) (a.continuous_embed b) (y := a.center u b h)
    (p.inside u)).mpr (p.hodge u)

end Branch

variable (a)
structure Slices where
  branch : a.Branch
  sheets : ∀ (u : a.disk) (b : Fin a.m → kbar) (h : liftPoint b = u.val)
    (i : Fin n), Transcendental kbar (a.point u i) →
    Nonempty (FineMotion.Pullback (fun x : a.slice b => x.val) i (a.center u b h)
      (branch.restriction b))

def diskCoord (u : a.disk) (x : Fin n → ℂ) : a.disk := by
  classical
  exact if h : x ∘ a.j ∈ a.disk then ⟨_,h⟩ else u

theorem coord_eq (u v : a.disk) : a.diskCoord u (a.point v) = v := by
  classical
  simp [diskCoord,a.inverse,v.property]

def fiber (r : a.Branch) (u : a.disk) (b : Fin a.m → kbar) (h : liftPoint b = u.val) : Fiber a.disk a.point u where
  X := a.slice b
  lc := (a.localClosed b).locallyCompactSpace
  x := a.center u b h
  incl := Subtype.val
  inj := Subtype.val_injective
  base := rfl
  coord := a.diskCoord u
  inverse := a.coord_eq u
  fiber y := by
    classical
    have he := ((slice_eq _ _ _ _).mp y.property.2).2.trans h
    simp [diskCoord,he,u.property]
  defect := (r.restriction b).defect
  inside := r.inside u
  zero := r.center_hodge u b h
  branch := r.germ u b h

def chart (r : a.Slices) : Chart Y where
  m := a.m
  disk := a.disk
  op := a.op
  point := a.point
  cont := a.continuous
  lands := a.lands
  smooth := a.smooth
  conn := isPreconnected_iff_preconnectedSpace.mp a.connected
  denseSmooth := a.dense
  atlas := a.atlas
  patch := a.patch
  analytic := a.regular
  slices u h := a.fiber r.branch u h.choose h.choose_spec
  motion u h hn := by
    obtain ⟨i,hi⟩ := FineMotion.choose_coordinate _ hn
    obtain ⟨p⟩ := r.sheets u h.choose h.choose_spec i hi
    exact ⟨p.motion hi (r.branch.inside u) (r.branch.center_hodge u h.choose h.choose_spec)⟩

theorem HL (r : a.Slices) :
    ∃ I : Set (PeriodField.Poly (Fin n)), ∀ y, y ∈ Y ↔
      ∀ f ∈ I, PeriodField.evaluation y f = 0 :=
  AffineDescent.zeroSet (AffineDescent.descend (closed a.cdk)
    (SliceDescent.descent (a.chart r)))

def affine {T : Type*} {c : Lift.Coordinates T} {A : Set T}
    (b : Piece (c.embedding '' A)) (r : b.Slices) : Transfer.Affine c A :=
  ⟨closed b.cdk,b.chart r⟩

end Piece
end TateToHodge.ProjectedLocus
