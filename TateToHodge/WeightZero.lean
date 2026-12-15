import TateToHodge.HodgePoint

/-! # Local equations of a real weight-zero Hodge row

In a flat marking the nonzero Hodge projectors of the variation
are paired by conjugation. The dual row on the summand of degree j
has degree -j. Its squared norm is obtained from a fixed polarization
with the Weil sign on this summand. We use continuity only on the
marked chart. No hypothesis about isolated zeros is used.
-/
noncomputable section
namespace TateToHodge.WeightZero
open Set Module HodgePoint

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {U : Type} [AddCommGroup U] [Module ℂ U]

structure Mark (X : Type) [TopologicalSpace X] (U : Type)
    [AddCommGroup U] [Module ℂ U] (e : Dual ℂ U) where
  chart : Set X
  op : IsOpen chart
  n : ℕ
  degree : Fin n → ℤ
  away : ∀ j, degree j ≠ 0
  opposite : Fin n → Fin n
  negative : ∀ j, degree (opposite j) = - degree j
  proj : Fin n → X → U →ₗ[ℂ] U
  conj : U → U
  real : ∀ v, e (conj v) = star (e v)
  exchanged : ∀ j x, x ∈ chart → ∀ v, proj (opposite j) x (conj v) = conj (proj j x v)
  Q : Fin n → Dual ℂ U → ℝ
  positive : ∀ j x, x ∈ chart → 0 ≤ Q j (e.comp (proj j x))
  definite : ∀ j x, x ∈ chart → (Q j (e.comp (proj j x)) = 0 ↔ e.comp (proj j x) = 0)
  continuous : ∀ j, ContinuousOn (fun x => Q j (e.comp (proj j x))) chart

namespace Mark
variable {e : Dual ℂ U} (a : Mark X U e)

def first (x : X) : Submodule ℂ U :=
  ⨆ j, ⨆ (_ : 0 < a.degree j), LinearMap.range (a.proj j x)

def defect : Defect X where
  chart := a.chart
  op := a.op
  n := a.n
  value j x := a.Q j (e.comp (a.proj j x))
  cont := a.continuous
  nonneg := a.positive

theorem hodge {x : X} (hx : x ∈ a.chart) :
    a.defect.Hodge x ↔ a.first x ≤ LinearMap.ker e := by
  have he : a.defect.Hodge x ↔ ∀ j, e.comp (a.proj j x) = 0 :=
    forall_congr' (fun j => a.definite j x hx)
  rw [he,first]
  simp only [iSup_le_iff]
  constructor
  · rintro h j _ _ ⟨v,rfl⟩
    exact LinearMap.congr_fun (h j) v
  · intro h j
    apply LinearMap.ext
    intro v
    rcases lt_or_gt_of_ne (a.away j) with hn | hp
    · have ht : 0 < a.degree (a.opposite j) := by rw [a.negative]; omega
      have hc := LinearMap.mem_ker.mp
        (h (a.opposite j) ht (LinearMap.mem_range_self _ (a.conj v)))
      rw [a.exchanged _ _ hx,a.real] at hc
      exact star_eq_zero.mp hc
    · exact LinearMap.mem_ker.mp (h j hp (LinearMap.mem_range_self _ v))

/-- Restrict all the marked data before testing a point for Hodge type. -/
def pull (f : Y → X) (hf : Continuous f) : Mark Y U e where
  chart := f ⁻¹' a.chart
  op := a.op.preimage hf
  n := a.n
  degree := a.degree
  away := a.away
  opposite := a.opposite
  negative := a.negative
  proj j y := a.proj j (f y)
  conj := a.conj
  real := a.real
  exchanged j _ hy := a.exchanged j _ hy
  Q := a.Q
  positive j _ hy := a.positive j _ hy
  definite j _ hy := a.definite j _ hy
  continuous j := (a.continuous j).comp hf.continuousOn (mapsTo_preimage _ _)

theorem first_pull (f : Y → X) (hf : Continuous f) (y : Y) :
    (a.pull f hf).first y = a.first (f y) := rfl

theorem restricted (f : Y → X) (hf : Continuous f) {y : Y} (hy : f y ∈ a.chart) :
    (a.pull f hf).defect.Hodge y ↔ a.first (f y) ≤ LinearMap.ker e :=
  a.hodge hy

end Mark
end TateToHodge.WeightZero
