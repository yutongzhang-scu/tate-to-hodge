import TateToHodge.UnitLattice
import TateToHodge.UnitMatrix

/-! # Smooth coordinates on the common spread

The graph coordinates are included in the affine embedding before
passing to the common cover. Distances for both flags are measured
using the projections in this same chart. Only differentiability at
the lift is needed for the local bound.
-/
noncomputable section
namespace TateToHodge.Mon
open Augment MatrixPeriods PeriodField GenericFrame Module WireComparison Filter Topology

variable {ι : Type} {n r : ℕ} {y : ι → ℂ} {C : GroupOf n}

structure Chart (y : ι → ℂ) (C : GroupOf n) where
  base : Marking.Base
  idx : Idx ι n → Fin base.n
  onGraph : ∀ z : base.locus, z.val ∘ idx ∈ locus (point y C)
  lift : base.x ∘ idx = point y C

namespace Chart
variable (a : Chart y C)

def graph (z : a.base.locus) : locus (point y C) := ⟨_,a.onGraph z⟩
def start : a.base.locus := ⟨a.base.x,a.base.onBase⟩
theorem initial : a.graph a.start = ⟨point y C,genericPoint _⟩ := Subtype.ext a.lift
def poly (j : Idx ι n) : Poly (Fin a.base.n) := MvPolynomial.X (a.idx j)

theorem regular (z : a.base.locus) (j) :
    evaluation z.val (a.poly j) = (a.graph z).val j := MvPolynomial.aeval_X _ _

def down (z : a.base.locus) : ι → ℂ := fun i => z.val (a.idx (.inl i))

theorem in_locus (z : a.base.locus) : a.down z ∈ locus y :=
  projection y C (a.graph z)

theorem center : a.down a.start = y := funext fun i => congrFun a.lift (.inl i)

theorem coord (i : ι) : evaluation a.base.x (a.poly (.inl i)) = y i :=
  (a.regular a.start (.inl i)).trans (congrFun a.center i)

theorem distance [Fintype ι] (z : a.base.locus) :
    dist (a.down z) y ≤ dist z.val a.base.x := by
  have he := congrArg (dist (a.down z)) a.center.symm
  refine le_trans he.le ?_
  apply (dist_pi_le_iff dist_nonneg).mpr
  exact fun i => dist_le_pi_dist _ _ (a.idx (.inl i))

end Chart

variable {a : Marking.Base}
abbrev Projections (r d : ℕ) := Fin (2*d+1) → W r →L[ℂ] W r

/-- Local extensions of the orthogonal projection matrices of the first
and second flags in the Betti chart. The dormant flag has finitely many
relevant levels. -/
structure Variation (a : Marking.Base) (r d : ℕ) where
  active : (Fin a.n → ℂ) → W r →L[ℂ] W r
  dormant : (Fin a.n → ℂ) → Projections r d
  differentiableA : DifferentiableAt ℝ active a.x
  differentiableG : DifferentiableAt ℝ dormant a.x

namespace Variation
variable {d : ℕ} (u : Variation a r d)

theorem distortion :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ z in 𝓝 a.x,
      dist (u.active z) (u.active a.x) ≤ c * dist z a.x ∧
      dist (u.dormant z) (u.dormant a.x) ≤ c * dist z a.x := by
  obtain ⟨A,hA,bA⟩ := u.differentiableA.isBigO_sub.exists_nonneg
  obtain ⟨G,_,bG⟩ := u.differentiableG.isBigO_sub.exists_nonneg
  refine ⟨max A G,hA.trans (le_max_left _ _),?_⟩
  filter_upwards [bA.bound,bG.bound] with z hz he
  simp only [dist_eq_norm]
  exact ⟨hz.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
    he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

def control : Plan.Distortion a where
  active z := dist (u.active z) (u.active a.x)
  dormant z := dist (u.dormant z) (u.dormant a.x)
  C := u.distortion.choose
  nonneg := u.distortion.choose_spec.1
  localBound := u.distortion.choose_spec.2.mono fun _ h _ => h

end Variation
end TateToHodge.Mon
