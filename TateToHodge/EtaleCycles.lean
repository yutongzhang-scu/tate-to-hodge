import TateToHodge.EtaleTwist
import TateToHodge.BettiChow

/-! # The twisted étale cycle class map over a number field

The external comparison is the usual comparison isomorphism with
compatibility on integral cycles. All of the source, target, twists
and Galois invariants of the cycle class map are defined here or in the
imported modules. Descent to Chow and the transfer of surjectivity
to the Betti marking are deductions.
-/
noncomputable section
namespace TateToHodge.Etale
open Geometry TensorProduct CategoryTheory CategoryTheory.Limits

variable {p : ℕ} {K : Type} [Field K] [CharZero K] [FiniteDimensional ℚ K] [Algebra K Ω]
    (Y : Variety K)

/-- Étale classes of integral cycles, in the fixed Tate trivialization. -/
structure Classes (p : ℕ) where
  cl : ∀ {K : Type} [Field K] [CharZero K] [FiniteDimensional ℚ K] [Algebra K Ω]
    (Y : Variety K), Y.Cycle p →ₗ[ℤ] H Y p

/-- Artin comparison with the arithmetic action in the chosen marking
and the comparison theorem for cycle classes. -/
structure Comparison (t : Theory p) (a : Classes p) where
  e : ∀ {X} (M : Model X), H M.Y p ≃ₗ[Dyadic] V p X
  equivariant : ∀ {X} (M : Model X) (σ : M.Γ) v,
    e M (action M.Y p σ v) = t.rho M σ (e M v)
  cycles : ∀ {X} (M : Model X) c, e M (a.cl M.Y c) = t.over M c

def complex : Variety ℂ := Y.baseChange ((algebraMap Ω ℂ).comp (algebraMap K Ω))

def model : Model (complex Y) where
  E := K
  Y := Y
  projection := pullback.fst _ _
  cartesian := IsPullback.of_hasPullback _ _

namespace Comparison
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000
variable {t : Theory p} {a : Classes p} (b : Comparison t a) {X : Variety ℂ} (M : Model X)

include b in
theorem class_fixed (c : Y.Cycle p) : a.cl Y c ∈ fixed Y p := by
  apply (fixed_iff _ _ _).mpr
  intro σ
  apply (b.e (model Y)).injective
  have he : b.e (model Y) (a.cl Y c) = t.over (model Y) c := b.cycles (model Y) c
  exact (b.equivariant (model Y) σ _).trans (by
    rw [he]
    exact (t.invariant_iff (model Y) _).mp (t.invariant_cycle (model Y) c) σ)

include b in
theorem principal (c : Y.Cycle p) (hc : c ∈ Y.rationalEquivalence p) :
    a.cl Y c = 0 := by
  apply (b.e (model Y)).injective
  have he : b.e (model Y) (a.cl Y c) = t.over (model Y) c := b.cycles (model Y) c
  rw [he,LinearEquiv.map_zero]
  change scalar p (complex Y) (t.cl _ (t.base (model Y) c)) = 0
  rw [LinearMap.mem_ker.mp (t.vanishes _ (t.flat (model Y) c hc)),map_zero]

def intoFixed : Y.Cycle p →ₗ[ℤ] fixed Y p :=
  (a.cl Y).codRestrict ((fixed Y p).restrictScalars ℤ) (b.class_fixed Y)

def descend {P : Type} {Q : Type 2} [AddCommGroup P] [AddCommMonoid Q] [Module ℤ Q] (R : Submodule ℤ P)
    (u : P →ₗ[ℤ] Q) (h : ∀ x ∈ R, u x = 0) : P ⧸ R →ₗ[ℤ] Q := by
  letI : AddCommGroup Q := Module.addCommMonoidToAddCommGroup ℤ
  exact R.liftQ u (fun x hx => LinearMap.mem_ker.mpr (h x hx))

def onChow : Y.Chow p →ₗ[ℤ] fixed Y p :=
  descend (P := Y.Cycle p) (Q := ↥(fixed Y p)) (Y.rationalEquivalence p) (b.intoFixed Y)
    (fun c hc => Subtype.ext (b.principal Y c hc))

/-- Equation (1) of the manuscript, with the scalar factor on the left. -/
def cycle : (Dyadic ⊗[ℤ] Y.Chow p) →ₗ[Dyadic] fixed Y p :=
  (b.onChow Y).liftBaseChange Dyadic

theorem cycle_mk (z : Y.Cycle p) (d : Dyadic) :
    (b.cycle Y (d ⊗ₜ[ℤ] (Y.rationalEquivalence p).mkQ z)).val = d • a.cl Y z := by
  rw [cycle,LinearMap.liftBaseChange_tmul]
  rfl

theorem invariant (v : H M.Y p) :
    v ∈ fixed M.Y p ↔ b.e M v ∈ t.invariants M := by
  rw [fixed_iff,t.invariant_iff]
  exact ⟨fun h σ => by rw [← b.equivariant,h], fun h σ =>
    (b.e M).injective ((b.equivariant M σ v).trans (h σ))⟩

/-- Restriction of comparison is an isomorphism on the fixed spaces. -/
def fixedEquiv : fixed M.Y p ≃ₗ[Dyadic] t.invariants M where
  toFun u := ⟨b.e M u.val,(b.invariant M _).mp u.property⟩
  invFun u := ⟨(b.e M).symm u.val,(b.invariant M _).mpr (by
    rw [LinearEquiv.apply_symm_apply]
    exact u.property)⟩
  left_inv u := Subtype.ext ((b.e M).symm_apply_apply u.val)
  right_inv u := Subtype.ext ((b.e M).apply_symm_apply u.val)
  map_add' u v := Subtype.ext (map_add (b.e M) u.val v.val)
  map_smul' d u := Subtype.ext (map_smul (b.e M) d u.val)

/-- The comparison square commutes on the entire tensor product. -/
theorem commute (x : Dyadic ⊗[ℤ] M.Y.Chow p) :
    b.fixedEquiv M (b.cycle M.Y x) = t.cycle2 M x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [LinearMap.map_zero,LinearEquiv.map_zero,LinearMap.map_zero]
  | add x y hx hy => rw [LinearMap.map_add,LinearEquiv.map_add,LinearMap.map_add,hx,hy]
  | tmul d z =>
    obtain ⟨c,rfl⟩ := (M.Y.rationalEquivalence p).mkQ_surjective z
    apply Subtype.ext
    let v := d ⊗ₜ[ℤ] (M.Y.rationalEquivalence p).mkQ c
    change b.e M (b.cycle M.Y v).val = (t.cycle2 M v).val
    unfold v
    rw [cycle_mk,t.cycle2_mk,LinearEquiv.map_smul,b.cycles]

theorem surjective_iff :
    Function.Surjective (b.cycle M.Y) ↔ Function.Surjective (t.cycle2 M) := by
  constructor
  · intro h v
    obtain ⟨x,hx⟩ := h ((b.fixedEquiv M).symm v)
    exact ⟨x,by rw [← b.commute,hx,LinearEquiv.apply_symm_apply]⟩
  · intro h v
    obtain ⟨x,hx⟩ := h (b.fixedEquiv M v)
    exact ⟨x,(b.fixedEquiv M).injective ((b.commute M x).trans hx)⟩

abbrev Tate : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] [FiniteDimensional ℚ K] [Algebra K Ω]
    (Y : Variety K), Function.Surjective (b.cycle Y)

theorem tate_iff : b.Tate ↔ t.Tate := by
  constructor
  · intro h X M
    exact (b.surjective_iff M).mp (h M.Y)
  · intro h K _ _ _ _ Y
    exact (b.surjective_iff (model Y)).mpr (h (model Y))

end Comparison
end TateToHodge.Etale
