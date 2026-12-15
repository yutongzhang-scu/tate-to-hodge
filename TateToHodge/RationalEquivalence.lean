import TateToHodge.SmoothProjective
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.Length

/-! # Rational equivalence for codimension cycles

A principal cycle comes from a nonzero rational function on an integral
closed subscheme. At a codimension-one point of that subscheme we use the
difference of two module lengths. The subscheme need not be normal.
The definition uses the graph of the divisor map on finite cycles.
-/
noncomputable section
namespace TateToHodge.Geometry
open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Divisor
variable {A K : Type} [CommRing A] [Field K] [Algebra A K]

def principalLength (a : A) : ℕ∞ :=
  Module.length A (A ⧸ Ideal.span ({a} : Set A))

/-- The local order of a fraction, with finite length witnesses. -/
def HasOrder (A : Type) [CommRing A] [Algebra A K] (f : K) (n : ℤ) : Prop :=
  ∃ a b : A, a ≠ 0 ∧ b ≠ 0 ∧ f * algebraMap A K b = algebraMap A K a ∧
    ∃ r s : ℕ, principalLength a = r ∧ principalLength b = s ∧ n = (r : ℤ) - s

/-- Additivity of the colength of a product. The injection in the
short exact sequence is multiplication by b. -/
theorem principalLength_mul [IsDomain A] (a b : A) (hb : b ≠ 0) :
    principalLength (a*b) = principalLength a + principalLength b := by
  let I := Ideal.span ({a} : Set A)
  let J := Ideal.span ({b} : Set A)
  let P := Ideal.span ({a*b} : Set A)
  let u := I.mapQ P (LinearMap.mulLeft A b) (by
    intro x hx
    obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp hx
    exact Ideal.mem_span_singleton.mpr ⟨z, by rw [LinearMap.mulLeft_apply, mul_left_comm,
      mul_assoc]⟩)
  let v := P.mapQ J (LinearMap.id (R := A)) (by
    intro x hx
    obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp hx
    exact Ideal.mem_span_singleton.mpr ⟨a*z, by simp only [LinearMap.id_apply,
      mul_left_comm b a z, mul_assoc]⟩)
  have hu : Function.Injective u := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y,rfl⟩ := I.mkQ_surjective x
    change P.mkQ (b*y) = 0 at hx
    obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero P).mp hx)
    refine (Submodule.Quotient.mk_eq_zero I).mpr (Ideal.mem_span_singleton.mpr
      ⟨z,mul_left_cancel₀ hb ?_⟩)
    rw [hz,mul_assoc,mul_left_comm a b z]
  have hv : Function.Surjective v := by
    intro x
    obtain ⟨y,rfl⟩ := J.mkQ_surjective x
    exact ⟨P.mkQ y,rfl⟩
  have h : Function.Exact u v := by
    intro x
    obtain ⟨y,rfl⟩ := P.mkQ_surjective x
    change J.mkQ y = 0 ↔ _
    constructor
    · intro hy
      obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero J).mp hy)
      exact ⟨I.mkQ z,rfl⟩
    · rintro ⟨z,hz⟩
      obtain ⟨q,rfl⟩ := I.mkQ_surjective z
      change v (P.mkQ y) = 0
      rw [← hz]
      exact (Submodule.Quotient.mk_eq_zero J).mpr (Ideal.mem_span_singleton.mpr ⟨q,rfl⟩)
  exact Module.length_eq_add_of_exact u v hu hv h

/-- Independence of the numerator, denominator and length witnesses. -/
theorem HasOrder.unique [IsFractionRing A K] {f : K} {n m : ℤ}
    (hn : HasOrder A f n) (hm : HasOrder A f m) : n = m := by
  letI : IsDomain A := (IsFractionRing.injective A K).isDomain
  obtain ⟨a,b,_,hb,h₁,r,s,hr,hs,rfl⟩ := hn
  obtain ⟨c,d,_,hd,h₂,u,v,hu,hv,rfl⟩ := hm
  have hac : a*d = c*b := by
    apply IsFractionRing.injective A K
    rw [map_mul,map_mul,← h₁,← h₂,mul_right_comm]
  have hl : principalLength a + principalLength d = principalLength c + principalLength b := by
    rw [← principalLength_mul a d hd,← principalLength_mul c b hb,hac]
  rw [hr,hs,hu,hv,← ENat.coe_add,← ENat.coe_add,ENat.coe_inj] at hl
  omega

end Divisor

namespace Variety
variable {k : Type} [Field k] (X : Variety k) (p : ℕ)

/-- An integral closed subscheme of codimension one less than p. -/
structure Support where
  Z : Scheme.{0}
  [integral : IsIntegral Z]
  i : Z ⟶ X.scheme
  closed : IsClosedImmersion i
  codim : ∃ q : ℕ, p = q + 1 ∧
    ringKrullDim (X.scheme.presheaf.stalk (i.base (genericPoint Z))) = q

attribute [instance] Support.integral

variable {X p}
namespace Support
variable (W : X.Support p)

def LiesOver (x : X.PrimeCycle p) (z : W.Z) : Prop :=
  W.i.base z = x.val ∧ ringKrullDim (W.Z.presheaf.stalk z) = 1

def IsDivisor (f : W.Z.functionField) (c : X.Cycle p) : Prop :=
  ∀ x : X.PrimeCycle p,
    (∀ z : W.Z, W.LiesOver x z → Divisor.HasOrder (W.Z.presheaf.stalk z) f (c x)) ∧
    ((¬ ∃ z : W.Z, W.LiesOver x z) → c x = 0)

theorem IsDivisor.unique {W : X.Support p} {f : W.Z.functionField} {c d : X.Cycle p}
    (h : W.IsDivisor f c) (h' : W.IsDivisor f d) : c = d := by
  ext x
  by_cases hx : ∃ z : W.Z, W.LiesOver x z
  · obtain ⟨z,hz⟩ := hx
    exact ((h x).1 z hz).unique ((h' x).1 z hz)
  · rw [(h x).2 hx,(h' x).2 hx]

end Support

def Principal (c : X.Cycle p) : Prop :=
  ∃ (W : X.Support p) (f : W.Z.functionField), f ≠ 0 ∧ W.IsDivisor f c

def rationalEquivalence (X : Variety k) (p : ℕ) : Submodule ℤ (X.Cycle p) :=
  Submodule.span ℤ {c | Principal c}

abbrev Chow (X : Variety k) (p : ℕ) := X.Cycle p ⧸ X.rationalEquivalence p

theorem kills_iff {T : Type} [AddCommGroup T] (cl : X.Cycle p →ₗ[ℤ] T) :
    X.rationalEquivalence p ≤ LinearMap.ker cl ↔ ∀ c, Principal c → cl c = 0 := by
  rw [rationalEquivalence,Submodule.span_le]
  exact Iff.rfl

theorem rationalEquivalence_zero (X : Variety k) : X.rationalEquivalence 0 = ⊥ := by
  apply bot_unique
  rw [rationalEquivalence,Submodule.span_le]
  rintro c ⟨W,_,_,_⟩
  obtain ⟨q,hq,_⟩ := W.codim
  exact (Nat.succ_ne_zero q hq.symm).elim

end Variety
end TateToHodge.Geometry
