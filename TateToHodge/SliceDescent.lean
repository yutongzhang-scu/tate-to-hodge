import TateToHodge.PolynomialDescent
import TateToHodge.Escape
import TateToHodge.HodgePoint
import TateToHodge.ArithmeticOrbit

/-! # From isolated slices to bounded degree equations of a branch
Algebraic tuples are dense on the open parameter domain. Analytic uniqueness propagates vanishing across the connected smooth locus.
-/

namespace TateToHodge.SliceDescent
open TensorProduct Filter Set Topology PolynomialDescent MulAction

/-- A counterexample at an isolated point would supply a sequence of
positive-dimensional sheets. The last field only uses the fixed part
for those scales at which the row is monodromy invariant. -/
structure Sheets where
  X : Type
  [top : TopologicalSpace X]
  U : Set X
  op : IsOpen U
  compact : IsCompact (closure U)
  boundary : (frontier U).Nonempty
  defect : ↥(closure U) → ℝ
  continuous : Continuous defect
  positive : ∀ x (hx : x ∈ frontier U), 0 < defect ⟨x, frontier_subset_closure hx⟩
  p : ℕ → ↥(closure U)
  inside : ∀ᶠ n in atTop, (p n : X) ∈ U
  center : ↥(closure U)
  hodge : defect center = 0
  converge : Tendsto p atTop (𝓝 center)
  L : Type
  G : Type
  V : Type
  [field : Field L]
  [alg : Algebra ℚ L]
  [group : Group G]
  [add : AddCommGroup V]
  [mod : Module L V]
  [finite : FiniteDimensional L V]
  [action : MulAction G V]
  H : ℕ → Subgroup G
  v : V
  kernels : ArithmeticOrbit.Inputs L H v
  component : ∀ n, Escape.Component X U (p n : X)
  fixed_part : ∀ n, H n ≤ stabilizer G v → ∀ ha : (p n : X) ∈ U,
    ∀ z (γ : Path (component n).start z),
    Isolation.ConstantUntilExit U defect (p n : X) ha (Escape.projected (component n) γ)

theorem isolated (s : Sheets) : False := by
  letI := s.top
  letI := s.field
  letI := s.alg
  letI := s.group
  letI := s.add
  letI := s.mod
  letI := s.finite
  letI := s.action
  have hlim := (s.continuous.tendsto _).comp s.converge
  rw [s.hodge] at hlim
  have hn := Isolation.eventually_no_escape_of_defect_tendsto s.op s.compact
    s.boundary s.defect s.continuous s.positive s.p s.inside hlim
  have hf := ArithmeticOrbit.fixed (L := s.L) s.kernels
  obtain ⟨n, h, hi, hx⟩ := (hf.and (s.inside.and hn)).exists
  exact hx hi (Escape.escapes (s.component n) s.compact s.defect hi (s.fixed_part n h hi))

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {n : ℕ}

def liftPoint (x : Fin n → k) : Fin n → K := fun i => algebraMap k K (x i)

def rationalPoints (k : Type*) [Field k] [Algebra k K] (Y : Set (Fin n → K)) :
    Set (Fin n → k) := {x | liftPoint x ∈ Y}

noncomputable def equations (d : ℕ) (Y : Set (Fin n → K)) :
    Submodule K (PolynomialPieceOver K n d) :=
  FieldOfDefinition.commonKernel (fun a : Y => evaluationOver K n d a.1)

/-- Descent in every degree, with the scalar extension identified by the
monomial basis isomorphism. -/
def Descends (k : Type*) [Field k] [Algebra k K] (Y : Set (Fin n → K)) : Prop :=
  ∀ d, equations d Y = ((vanishingEquations n d (rationalPoints k Y)).baseChange K).map
    (polynomialPieceBaseChangeEquiv n d).toLinearMap

theorem equations_of_dense (Y : Set (Fin n → K))
    (density : ∀ d (f : PolynomialPieceOver K n d),
      (∀ x ∈ rationalPoints k Y, evaluationOver K n d (liftPoint x) f = 0) →
      ∀ y ∈ Y, evaluationOver K n d y f = 0) : Descends k Y := by
  intro d
  let e := polynomialPieceBaseChangeEquiv (k := k) (K := K) n d
  ext f
  have hv (t : K ⊗[k] PolynomialPieceOver k n d) :
      t ∈ (vanishingEquations n d (rationalPoints k Y)).baseChange K ↔
      ∀ a : rationalPoints k Y, evaluationOver K n d (liftPoint a.val) (e t) = 0 := by
    rw [mem_vanishingEquations_baseChange_iff]
    simp_rw [← evaluationAfterBaseChange_eq_extended]
    rfl
  simp only [equations, FieldOfDefinition.commonKernel, Submodule.mem_iInf,
    LinearMap.mem_ker, Submodule.mem_map]
  constructor
  · intro h
    refine ⟨e.symm f, (hv _).mpr ?_, e.apply_symm_apply f⟩
    intro a
    rw [e.apply_symm_apply]
    exact h ⟨_,a.property⟩
  · rintro ⟨t, ht, rfl⟩ y
    exact density d _ (fun x hx => (hv _).mp ht ⟨x,hx⟩) y y.property

structure Fiber (D : Type) (p : D → Fin n → K) (u : D) where
  X : Type
  [top : TopologicalSpace X]
  [lc : LocallyCompactSpace X]
  [reg : RegularSpace X]
  x : X
  incl : X → Fin n → K
  inj : Function.Injective incl
  base : incl x = p u
  coord : (Fin n → K) → D
  inverse : ∀ v, coord (p v) = v
  fiber : ∀ y, coord (incl y) = u
  defect : HodgePoint.Defect X
  inside : x ∈ defect.chart
  zero : defect.Hodge x
  branch : ∀ᶠ y in 𝓝 x, defect.Hodge y → incl y ∈ range p

omit [Field K] in
theorem Fiber.isolation {D : Type} {p : D → Fin n → K} {u : D}
    (s : Fiber D p u) : letI := s.top
                         ∀ᶠ y in 𝓝 s.x, s.defect.Hodge y → y = s.x := by
  letI := s.top
  filter_upwards [s.branch] with y h
  intro hy
  obtain ⟨v,hv⟩ := h hy
  have he : v = u := (s.inverse v).symm.trans ((congrArg s.coord hv).trans (s.fiber y))
  exact s.inj (hv.symm.trans ((congrArg p he).trans s.base.symm))

/-- Slice coordinates, and the identity theorem on the irreducible image.
The non-rational case needs the geometric and packet data of a sheet. -/
structure Chart (Y : Set (Fin n → ℂ)) where
  m : ℕ
  disk : Set (Fin m → ℂ)
  op : IsOpen disk
  point : disk → Fin n → ℂ
  cont : Continuous point
  lands : ∀ u, point u ∈ Y
  smooth : Set (Fin n → ℂ)
  [conn : PreconnectedSpace smooth]
  denseSmooth : Y ⊆ closure smooth
  atlas : Ground.Atlas smooth
  patch : ∃ x : smooth, ∀ᶠ y in 𝓝 x, y.val ∈ range point
  analytic : ∀ (p : MvPolynomial (Fin n) ℂ) x,
    AnalyticOnNhd ℂ (fun z => MvPolynomial.eval (atlas.map x z).val p) (atlas.domain x)
  slices : ∀ u : disk, (∃ a : Fin m → kbar, liftPoint a = u.val) → Fiber disk point u
  motion : ∀ u : disk, ∀ (hu : ∃ a : Fin m → kbar, liftPoint a = u.val), (¬ ∃ a : Fin n → kbar, liftPoint a = point u) →
    let s := slices u hu
    letI := s.top
    Nonempty (HodgePoint.Motion s.defect s.x)
 
theorem descent {Y : Set (Fin n → ℂ)} (c : Chart Y) : Descends kbar Y := by
  classical
  letI := c.conn
  apply equations_of_dense
  intro d f h
  let g : (Fin n → ℂ) → ℂ := fun z => MvPolynomial.eval z f.val
  have cg : Continuous g := MvPolynomial.continuous_eval _
  let T := {u : c.disk | ∃ a : Fin c.m → kbar, liftPoint a = u.val}
  have hd : Dense T := Dense.preimage (f := fun x : c.disk => x.val) (s := range (liftPoint (k := kbar) (K := ℂ) (n := c.m))) (dense_tuples c.m) c.op.isOpenMap_subtype_val
  have hsub : T ⊆ {u | g (c.point u) = 0} := by
    intro u hu
    have hr : ∃ a : Fin n → kbar, liftPoint a = c.point u := by
      refine Classical.byContradiction (fun hn => ?_)
      let s := c.slices u hu
      letI := s.top
      letI := s.lc
      letI := s.reg
      obtain ⟨m⟩ := c.motion u hu hn
      exact HodgePoint.Motion.not_isolated m s.inside s.zero s.isolation
    obtain ⟨a,ha⟩ := hr
    have ha' : a ∈ rationalPoints kbar Y := by
      change liftPoint a ∈ Y
      rw [ha]
      exact c.lands u
    change g (c.point u) = 0
    rw [← ha]
    exact h a ha'
  have hz (u : c.disk) : g (c.point u) = 0 :=
    closure_minimal hsub (isClosed_eq (cg.comp c.cont) continuous_const) (hd u)
  obtain ⟨x,hx⟩ := c.patch
  have hall := Ground.identity c.atlas (fun y => g y.val) (c.analytic f.val) (x₀ := x) (by
    filter_upwards [hx] with y hy
    obtain ⟨u,hu⟩ := hy
    exact (congrArg g hu).symm.trans (hz u))
  have hs : c.smooth ⊆ {z | g z = 0} := fun z hzz => hall ⟨z,hzz⟩
  intro y hy
  exact closure_minimal hs (isClosed_eq cg continuous_const) (c.denseSmooth hy)

end TateToHodge.SliceDescent
