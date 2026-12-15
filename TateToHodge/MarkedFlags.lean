import TateToHodge.ArithmeticOrbit
import TateToHodge.RegularFlag
import TateToHodge.Graph

/-! # The comparison flag and the geometric inputs for orbit fixation

A rational class gives a row on the dual, with last coordinate one.
The arithmetic input is given before testing whether the row is Hodge.
The Hodge and nonzero hypotheses of the two inequalities are checked here.
-/
noncomputable section
namespace TateToHodge.MarkedFlags
open Module GenericFrame ArithmeticOrbit PeriodField MatrixPeriods Graph

variable {V A B : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B]

/-- The first step on the direct sum with the unit object. -/
def first (P : Submodule ℂ V) := P.prod (⊥ : Submodule ℂ ℂ)

theorem normalized (P : Submodule ℂ V) (e : V →ₗ[ℂ] ℂ) :
    first P ≤ LinearMap.ker (normalizedRow e) ↔ P ≤ LinearMap.ker e := by
  constructor
  · intro h x hx
    have hn := h (show (x,(0:ℂ)) ∈ first P from ⟨hx,Submodule.zero_mem _⟩)
    simpa [LinearMap.mem_ker,normalizedRow] using hn
  · intro h y hy
    change e y.1 + y.2 = 0
    rw [LinearMap.mem_ker.mp (h hy.1),show y.2 = 0 from hy.2,add_zero]

/-- Projection to a polarized summand P/P₀, realized by a splitting
P ∩ P₀ᗮ. Both maps are morphisms of variations. -/
theorem summand (inc : V →ₗ[ℂ] A) (proj : A →ₗ[ℂ] V) (inv : proj.comp inc = LinearMap.id)
    (P : Submodule ℂ V) (Q : Submodule ℂ A) (e : V →ₗ[ℂ] ℂ)
    (hi : ∀ y ∈ P, inc y ∈ Q) (hp : ∀ x ∈ Q, proj x ∈ P) :
    Q ≤ LinearMap.ker (e.comp proj) ↔ P ≤ LinearMap.ker e := by
  constructor
  · intro h y hy
    have he : proj (inc y) = y := LinearMap.congr_fun inv y
    exact (congrArg e he.symm).trans (LinearMap.mem_ker.mp (h (hi y hy)))
  · exact fun h x hx => h (hp x hx)

theorem clear (P : Submodule ℂ V) (e : V →ₗ[ℂ] ℂ) (N : ℕ) (hN : 0 < N) :
    P ≤ LinearMap.ker ((N : ℂ) • e) ↔ P ≤ LinearMap.ker e := by
  have hne : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have he : LinearMap.ker ((N : ℂ) • e) = LinearMap.ker e := by
    ext x
    simp [LinearMap.mem_ker,hne]
  rw [he]

theorem pair (P : Submodule ℂ V) (Q : Submodule ℂ B)
    (e : V →ₗ[ℂ] ℂ) (f : B →ₗ[ℂ] ℂ) :
    P.prod Q ≤ LinearMap.ker (e.coprod f) ↔
      P ≤ LinearMap.ker e ∧ Q ≤ LinearMap.ker f := by
  constructor
  · intro h
    constructor
    · intro x hx
      have he := h (show (x,(0:B)) ∈ P.prod Q from ⟨hx,Q.zero_mem⟩)
      simpa [LinearMap.mem_ker] using he
    · intro y hy
      have he := h (show ((0:V),y) ∈ P.prod Q from ⟨P.zero_mem,hy⟩)
      simpa [LinearMap.mem_ker] using he
  · rintro ⟨h,g⟩ x hx
    change e x.1 + f x.2 = 0
    rw [LinearMap.mem_ker.mp (h hx.1),LinearMap.mem_ker.mp (g hx.2),add_zero]

def eval (x : V) : Dual ℂ V →ₗ[ℂ] ℂ where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dual (P : Submodule ℂ V) (x : V) (hx : x ∈ P) :
    P.dualAnnihilator ≤ LinearMap.ker (eval x) := by
  intro f hf
  exact ((Submodule.mem_dualAnnihilator f).mp hf) x hx

variable {G L Y : Type*} [Group G] [Field L] [Algebra ℚ L] [AddCommGroup Y]
  [Module L Y] [MulAction G Y] {H : ℕ → Subgroup G} {v : Y}
  {ι : Type} {n : ℕ}

/-- The chosen smooth affine open of the comparison locus has a regular
coordinate over the original chart, with the specified generic value.
Finite covers can add further coordinates on the fixed spreading. -/
structure Presentation (L : Type*) [Field L] [Algebra ℚ L] [Module L Y]
    (H : ℕ → Subgroup G) (v : Y)
    (e : V →ₗ[ℂ] ℂ) (P : Submodule ℂ V) (y : ι → ℂ) (i : ι) (C : GroupOf n) where
  data : Data L H v
  mark : data.W ≃ₗ[ℂ] (V × ℂ)
  row : ∀ w, data.e w = normalizedRow e (mark w)
  flag : ∀ w, w ∈ data.flag.filtration 1 ↔ mark w ∈ first P
  baseMap : data.base.locus → locus (point y C)
  marked : baseMap ⟨data.base.x,data.base.onBase⟩ = ⟨point y C,genericPoint _⟩
  dimension : finrank ℂ data.W = n
  coordinates : Idx ι n → Poly (Fin data.base.n)
  regular : ∀ z j, evaluation z.val (coordinates j) = (baseMap z).val j
  returns : Transcendental kbar (evaluation data.base.x (coordinates (.inl i))) → data.A1
  compare : ∀ (h : Transcendental kbar (evaluation data.base.x (coordinates (.inl i)))),
    let b := data.basis.reindex (finCongr dimension)
    let F := firstStep y C b data.e ∘ baseMap
    SplitEquation (fun z : data.base.locus => z.val) F →
    Transverse (fun z => step (F z)) →
    (step (F ⟨data.base.x,data.base.onBase⟩) 1).comap
      (transform b C).toLinearMap = LinearMap.ker data.e →
    data.A2 (returns h)

namespace Presentation
variable {e : V →ₗ[ℂ] ℂ} {P : Submodule ℂ V} {y : ι → ℂ} {i : ι} {C : GroupOf n}
  (r : Presentation L H v e P y i C)

theorem nonzero : r.data.e ≠ 0 := by
  intro hz
  have h := r.row (r.mark.symm (0,1))
  rw [hz,r.mark.apply_symm_apply] at h
  simp [normalizedRow] at h

theorem hodge (hp : P ≤ LinearMap.ker e) : r.data.flag.filtration 1 ≤ LinearMap.ker r.data.e := by
  intro w hw
  rw [LinearMap.mem_ker,r.row]
  exact (normalized P e).mpr hp ((r.flag w).mp hw)

def coordinate := r.coordinates (.inl i)

theorem value : evaluation r.data.base.x r.coordinate = y i := by
  have h := r.regular ⟨_,r.data.base.onBase⟩ (.inl i)
  rw [r.marked] at h
  exact h

theorem admissible (ht : Transcendental kbar (y i)) :
    Transcendental kbar (evaluation r.data.base.x r.coordinate) := by
  rwa [r.value]

def basis := r.data.basis.reindex (finCongr r.dimension)

theorem split :
    SplitEquation (fun z : r.data.base.locus => z.val)
      (firstStep y C r.basis r.data.e ∘ r.baseMap) := by
  apply split_pull Subtype.val _ r.baseMap r.coordinates r.regular
  apply split_graph y C r.basis r.data.e r.nonzero
  intro j
  rw [basis,Basis.reindex_apply]
  obtain ⟨k,h,_⟩ := r.data.integralRow ((finCongr r.dimension).symm j)
  exact ⟨k,h⟩

def inputs (ht : Transcendental kbar (y i)) (hp : P ≤ LinearMap.ker e) :
    ArithmeticOrbit.Inputs L H v where
  data := r.data
  nonzero := r.nonzero
  hodge := r.hodge hp
  returns := r.returns (r.admissible ht)
  laws := r.compare (r.admissible ht) r.split (oneStep _) (by
    simp only [Function.comp_apply,r.marked,firstStep]
    exact active y C r.data.e (transform r.basis))

end Presentation
end TateToHodge.MarkedFlags
