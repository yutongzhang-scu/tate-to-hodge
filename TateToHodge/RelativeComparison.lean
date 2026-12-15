import TateToHodge.PairSpace

/-! # Dualizing relative cohomology in a flat frame

At each point of a marking chart we use the ordinary compatible
realization of the dual cohomology, with the integral
Betti lattice and the fixed-part theorem. The row and the equivalence
of its vanishing equations with Hodge membership are constructed here.
-/
noncomputable section
namespace TateToHodge.Geometry
open Module Mon CDK TensorProduct Set Filter Topology

theorem dual_test {V : Type} [AddCommGroup V] [Module ℂ V]
    (P : Submodule ℂ V) (x : V) :
    x ∈ P ↔ P.dualAnnihilator ≤ LinearMap.ker (MarkedFlags.eval x) := by
  constructor
  · exact MarkedFlags.dual P x
  · intro h
    exact (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff P x).mp
      (fun g hg => LinearMap.mem_ker.mp (h hg))

variable {p : ℕ} {X : Variety ℂ} {t : Theory p} {s : Spread X}
    {L : Systems} (l : LocalSystem t s) (w : B p X)

abbrev testRow (w : B p X) := MarkedFlags.eval ((1:ℂ) ⊗ₜ[ℚ] w)
abbrev MarkedDual (s : Spread X) (w : B p X) :=
  WeightZero.Mark (CDK.ambient s.x) (DualBetti p X) (testRow w)

def centerAt {w : B p X} (d : MarkedDual s w) (z : CDK.ambient s.x)
    (hz : z ∈ d.chart) : Focus (Fin s.n) (CDK.ambient s.x) where
  a := Subtype.val
  embedding := IsEmbedding.subtypeVal
  x := z
  neighbourhood := d.chart
  openSet := d.op
  inside := hz

/-- Standard cohomology realization on the smooth open of the ground-field
closure through z. The frame evaluates all Betti vectors in the fixed
integral coordinates of the unrestricted local system. -/
structure AtPoint (L : Systems) (d : MarkedDual s w)
    (z : CDK.ambient s.x) (hz : z ∈ d.chart) where
  G : Type
  Y : Type
  [group : Group G]
  [add : AddCommGroup Y]
  [mod : Module ℚ_[2] Y]
  [action : MulAction G Y]
  frame : Frame G Y (DualBetti p X)
  index : Fin frame.r ≃ Fin l.r
  coefficients : ∀ v j, frame.b j ((1:ℂ) ⊗ₜ[ℚ] v) = (l.b v (index j) : ℂ)
  first : frame.P = d.first z
  object : L.Present (centerAt d z hz) frame
  deligne : ∀ B u k Z y, L.Realizes object B u k Z y → Fixed d frame u k Z y

attribute [instance] AtPoint.group AtPoint.add AtPoint.mod AtPoint.action

/-- The filtration on the entire marked universal cover and the local
weight-zero decomposition of its dual. -/
structure Relative (L : Systems) (l : LocalSystem t s) where
  F : l.U → ℤ → Submodule ℂ (ℂ ⊗[ℚ] B p X)
  atBase : F l.start = t.F X
  classes : ∀ y v, v ∈ l.classes y ↔ (1:ℂ) ⊗ₜ[ℚ] v ∈ F y p
  chart : ∀ _u : l.U, ∀ w : B p X, MarkedDual s w
  localMark : ∀ u w, ∀ᶠ v in 𝓝 u, pointOf l v ∈ (chart u w).chart ∧
    (chart u w).first (pointOf l v) = (F v p).dualAnnihilator
  realizations : ∀ u w z hz, AtPoint l w L (chart u w) z hz

variable {l w} {d : MarkedDual s w} {z : CDK.ambient s.x} {hz : z ∈ d.chart}

def AtPoint.geometric (r : AtPoint l w L d z hz) (hw : Theory.InLattice l.b w) :
    Mon.Geometric L (centerAt d z hz) d where
  G := r.G
  Y := r.Y
  f := r.frame
  flag := r.first
  marked := Set.Subset.rfl
  integral j := by
    obtain ⟨k,hk⟩ := hw (r.index j)
    refine ⟨k,?_⟩
    change r.frame.b j ((1:ℂ) ⊗ₜ[ℚ] w) = _
    rw [r.coefficients,hk]
    norm_cast
  family := r.object
  fixed := r.deligne

theorem Relative.marked (r : Relative L l) : CDK.Markings L l := by
  intro u w hw
  let m : CDK.Marking L s.x :=
    { U := DualBetti p X
      e := testRow w
      d := r.chart u w
      comparison := fun z hz => ⟨(r.realizations u w z hz).geometric hw⟩ }
  refine ⟨m,?_⟩
  filter_upwards [r.localMark u w] with v hv
  refine ⟨hv.1,?_⟩
  change w ∈ l.classes v ↔ (r.chart u w).first (pointOf l v) ≤ LinearMap.ker (testRow w)
  rw [hv.2,r.classes]
  exact dual_test _ _

end TateToHodge.Geometry
