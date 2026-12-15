import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Packets of embeddings of a single closed point
The finite places in the height are accounted for by the denominator ideal of
the affine tuple. All embeddings in the packet are counted in the absolute
degree, even when they are required to extend a chosen embedding of a subfield.
-/
noncomputable section
namespace TateToHodge.NumberPackets
open Module Finset

variable {E K : Type*} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]

abbrev Emb (E : Type*) [Field E] [Algebra ℚ E] := E →ₐ[ℚ] ℂ

def number (E : Type*) [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E] :
    Emb E ≃ Fin (finrank ℚ E) :=
  Fintype.equivFinOfCardEq (AlgHom.card ℚ E ℂ)

def mass (s : Finset (Emb E)) : ℝ := (s.card : ℝ) / finrank ℚ E

theorem mass_pos {s : Finset (Emb E)} : 0 < mass s ↔ s.Nonempty := by
  have h : (0 : ℝ) < finrank ℚ E := by exact_mod_cast (finrank_pos : 0 < finrank ℚ E)
  rw [mass,lt_div_iff₀ h,zero_mul,Nat.cast_pos,card_pos]

variable [Field K] [Algebra ℚ K] [Algebra E K] [IsScalarTower ℚ E K]
  [FiniteDimensional E K] [FiniteDimensional ℚ K]

/-- All extensions of each selected embedding, with no multiplicity. -/
def lifts (K : Type*) [Field K] [Algebra ℚ K] [Algebra E K] [IsScalarTower ℚ E K]
    [FiniteDimensional ℚ K] (s : Finset (Emb E)) : Finset (Emb K) := by
  classical
  exact univ.filter fun σ => σ.restrictDomain E ∈ s

omit [FiniteDimensional ℚ E] [FiniteDimensional E K] in
@[simp] theorem mem_lifts (s : Finset (Emb E)) (σ : Emb K) :
    σ ∈ lifts K s ↔ σ.restrictDomain E ∈ s := by
  classical
  simp [lifts]

private def sigmaFiber {A B : Type*} {C : B → Type*} (e : A ≃ Σ b, C b) (b : B) :
    {x : A // (e x).1 = b} ≃ C b where
  toFun x := cast (congrArg C x.property) (e x.val).2
  invFun y := ⟨e.symm ⟨b,y⟩,by rw [e.apply_symm_apply]⟩
  left_inv x := by
    apply Subtype.ext
    apply e.injective
    simp only [Equiv.apply_symm_apply]
    exact Sigma.ext x.property.symm (cast_heq _ _)
  right_inv y := by
    apply eq_of_heq
    exact (cast_heq _ _).trans (by
      have h : e (e.symm ⟨b,y⟩) = ⟨b,y⟩ := e.apply_symm_apply _
      exact Sigma.mk.inj h |>.2)

omit [FiniteDimensional ℚ E] [FiniteDimensional ℚ K] in
/-- Count the fiber of restriction using the algebra structure on the target
induced by this particular embedding. -/
theorem fiber_count (f : Emb E) :
    Nat.card {σ : Emb K // σ.restrictDomain E = f} = finrank E K := by
  letI : Algebra E ℂ := f.toRingHom.toAlgebra
  let e := algHomEquivSigma (A := ℚ) (B := E) (C := K) (D := ℂ)
  letI : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  exact (Nat.card_congr (sigmaFiber e f)).trans
    (Nat.card_eq_fintype_card.trans (AlgHom.card E K ℂ))

omit [FiniteDimensional ℚ E] in
theorem lifts_card (s : Finset (Emb E)) :
    (lifts K s).card = s.card * finrank E K := by
  classical
  let r : Emb K → Emb E := fun σ => σ.restrictDomain E
  rw [card_eq_sum_card_fiberwise (show Set.MapsTo r (lifts K s) s from
    fun σ h => (mem_lifts s σ).mp h)]
  have hc (f : Emb E) (hf : f ∈ s) :
      ((lifts K s).filter fun σ => r σ = f).card = finrank E K := by
    have he : ((lifts K s).filter fun σ => r σ = f) =
        univ.filter (fun σ => σ.restrictDomain E = f) := by
      ext σ
      simp [r]
      intro he
      simpa [he] using hf
    rw [he,← Fintype.card_subtype,← Nat.card_eq_fintype_card]
    exact fiber_count _
  rw [sum_congr rfl hc,sum_const,smul_eq_mul]

omit [FiniteDimensional ℚ E] in
theorem mass_lifts (s : Finset (Emb E)) : mass (lifts K s) = mass s := by
  have h : (finrank E K : ℝ) ≠ 0 := by exact_mod_cast (finrank_pos : 0 < finrank E K).ne'
  rw [mass,mass,lifts_card,← finrank_mul_finrank ℚ E K,Nat.cast_mul,Nat.cast_mul,
    mul_div_mul_right _ _ h]

variable {n : ℕ}

/-- Additive subgroup of the ring of integers clearing every coordinate. -/
def denominator (z : Fin n → E) : AddSubgroup (integralClosure ℤ E) where
  carrier := {c | ∀ i, IsIntegral ℤ ((c : E) * z i)}
  zero_mem' := by intro i; simp only [Subalgebra.coe_zero,zero_mul]; exact isIntegral_zero
  add_mem' := by
    intro a b ha hb i
    simp only [Subalgebra.coe_add,add_mul]
    exact (ha i).add (hb i)
  neg_mem' := by
    intro a ha i
    simp only [Subalgebra.coe_neg,neg_mul]
    exact (ha i).neg

def height (z : Fin n → E) : ℝ :=
  (Real.log (denominator z).index +
    ∑ σ : Emb E, Real.log (max 1 ‖fun i => σ (z i)‖)) / finrank ℚ E

theorem height_nonneg (z : Fin n → E) : 0 ≤ height z := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply add_nonneg
  · rcases Nat.eq_zero_or_pos (denominator z).index with h|h
    · simp [h]
    · exact Real.log_nonneg (by exact_mod_cast h)
  · exact sum_nonneg fun _ _ => Real.log_nonneg (le_max_left _ _)

end TateToHodge.NumberPackets
