import TateToHodge.GenericFrame

/-! # A regular split equation on the comparison graph

An integral Betti row gives a split equation over the algebraic numbers
on the entire graph. Its kernel is the first step of the active flag.
The matrix C itself is allowed to have transcendental entries.
-/
noncomputable section
namespace TateToHodge.GenericFrame
open MatrixPeriods PeriodField MvPolynomial Module

variable {n : ℕ} {ι : Type} (y : ι → ℂ) (A : GroupOf n)

def universal (ι : Type) (n : ℕ) : Matrix (Fin n) (Fin n) (Poly (Idx ι n)) :=
  Matrix.of fun i j => X (matrixIndices n (MatrixPeriods.index n (i,j)))

def reciprocal (ι : Type) (n : ℕ) : Matrix (Fin n) (Fin n) (Poly (Idx ι n)) :=
  (X (.inr none) : Poly (Idx ι n)) • (universal ι n).adjugate

variable (z : locus (point y A))

theorem universal_eval :
    (evaluation z.val).mapMatrix (universal ι n) = (σ y A z).val := by
  ext i j
  change evaluation z.val (X (matrixIndices n (MatrixPeriods.index n (i,j)))) = _
  rw [aeval_X]
  have h := congrFun (invertible y A z).choose_spec (MatrixPeriods.index n (i,j))
  rw [entry] at h
  exact h.symm

theorem inverse_det : z.val (.inr none) = (σ y A z).val.det⁻¹ := by
  have h := z.property _ (belongs y A)
  rw [graph_eval,sub_eq_zero,← (invertible y A z).choose_spec,determinant_eval,
    matrix_entries] at h
  exact eq_inv_of_mul_eq_one_left h

set_option maxHeartbeats 450000 in
theorem reciprocal_eval :
    (evaluation z.val).mapMatrix (reciprocal ι n) = ((σ y A z)⁻¹).val := by
  rw [Matrix.GeneralLinearGroup.coe_inv,Matrix.inv_def,Ring.inverse_eq_inv,← inverse_det,
    ← universal_eval,← AlgHom.map_adjugate]
  ext i j
  change evaluation z.val ((X (.inr none) : Poly (Idx ι n)) • (universal ι n).adjugate i j) =
    z.val (.inr none) • evaluation z.val ((universal ι n).adjugate i j)
  rw [smul_eq_mul,map_mul,aeval_X,smul_eq_mul]

variable {W : Type*} [AddCommGroup W] [Module ℂ W] (b : Basis (Fin n) ℂ W)
    (e : W →ₗ[ℂ] ℂ)

def transform (g : GroupOf n) : W ≃ₗ[ℂ] (Fin n → ℂ) :=
  b.equivFun.trans (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv

theorem transform_apply (g : GroupOf n) (w : W) :
    transform b g w = g.val.mulVec (b.equivFun w) := by
  exact Matrix.GeneralLinearGroup.toLin_apply g _

theorem transform_symm (g : GroupOf n) (v : Fin n → ℂ) :
    b.equivFun ((transform b g).symm v) = (g⁻¹).val.mulVec v := by
  apply (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv.injective
  change transform b g ((transform b g).symm v) = g.val.mulVec ((g⁻¹).val.mulVec v)
  rw [LinearEquiv.apply_symm_apply,Matrix.mulVec_mulVec,Units.mul_inv,Matrix.one_mulVec]

def firstStep (z : locus (point y A)) : Submodule ℂ (Fin n → ℂ) :=
  (LinearMap.ker e).map (transform b (σ y A z)).toLinearMap

def rowPolynomial (ι : Type) (c : Fin n → kbar) (j : Fin n) : Poly (Idx ι n) :=
  ∑ i, reciprocal ι n i j * C (c i)

theorem row_eval {c : Fin n → kbar} (hc : ∀ i, e (b i) = c i) (v : Fin n → ℂ) :
    ∑ j, evaluation z.val (rowPolynomial ι c j) * v j =
      e ((transform b (σ y A z)).symm v) := by
  conv => rhs; rw [← b.sum_equivFun ((transform b (σ y A z)).symm v),map_sum]
  simp_rw [map_smul,hc,smul_eq_mul,transform_symm,← reciprocal_eval,
    rowPolynomial,map_sum,map_mul,aeval_C,Finset.sum_mul,Matrix.mulVec,dotProduct]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    mul_right_comm _ _ _


/-- A polynomial equation with a polynomial right inverse. This gives a
direct summand on every restriction, including the chosen affine open. -/
def SplitEquation {κ : Type} {S : Type} (a : S → κ → ℂ)
    (F : S → Submodule ℂ (Fin n → ℂ)) : Prop :=
  ∃ r s : Fin n → Poly κ, ∀ t : S,
    (∀ v, v ∈ F t ↔ ∑ j, evaluation (a t) (r j) * v j = 0) ∧
    ∑ j, evaluation (a t) (r j) * evaluation (a t) (s j) = 1

theorem split_pull {κ τ : Type} {S T : Type} (a : S → κ → ℂ) (f : T → τ → ℂ)
    (π : T → S) (p : κ → Poly τ) (hp : ∀ x i, evaluation (f x) (p i) = a (π x) i)
    {F : S → Submodule ℂ (Fin n → ℂ)} (h : SplitEquation a F) :
    SplitEquation f (F ∘ π) := by
  obtain ⟨r,s,h⟩ := h
  refine ⟨bind₁ p ∘ r,bind₁ p ∘ s,fun x => ?_⟩
  have he : ∀ g : Poly κ, evaluation (f x) (bind₁ p g) = evaluation (a (π x)) g := by
    intro g
    rw [aeval_bind₁]
    exact congrArg (fun u => evaluation u g) (funext (hp x))
  simp only [Function.comp_apply,he]
  exact h (π x)

theorem pivot (hne : e ≠ 0) : ∃ i, e (b i) ≠ 0 := by
  by_contra! h
  exact hne (b.ext fun i => h i)

theorem section_eval (i : Fin n) (u : kbar) :
    (fun j => evaluation z.val (universal ι n j i * C u)) =
      transform b (σ y A z) ((u : ℂ) • b i) := by
  rw [transform_apply,map_smul,Matrix.mulVec_smul,← universal_eval]
  funext j
  rw [map_mul,aeval_C]
  simp only [Matrix.mulVec,dotProduct,Basis.equivFun_self, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,if_true,Pi.smul_apply,smul_eq_mul]
  exact mul_comm _ _

theorem split_graph (hne : e ≠ 0) (hint : ∀ j, ∃ c : ℤ, e (b j) = (c:ℂ)) :
    SplitEquation (fun t : locus (point y A) => t.val) (firstStep y A b e) := by
  choose k hk using hint
  let c : Fin n → kbar := fun i => k i
  have hc (i : Fin n) : e (b i) = c i := by simpa [c] using hk i
  obtain ⟨i,hi⟩ := pivot b e hne
  let u := (c i)⁻¹
  refine ⟨rowPolynomial ι c,fun j => universal ι n j i * C u,fun t => ⟨fun v => ?_,?_⟩⟩
  · rw [row_eval y A t b e hc]
    constructor
    · rintro ⟨w,hw,rfl⟩
      change e ((transform b (σ y A t)).symm (transform b (σ y A t) w)) = 0
      rw [LinearEquiv.symm_apply_apply]
      exact hw
    · intro h
      exact ⟨_,h,(transform b (σ y A t)).apply_symm_apply v⟩
  · have h := row_eval y A t b e hc
      (fun j => evaluation t.val (universal ι n j i * C u))
    refine h.trans ?_
    rw [section_eval y A t b i u,LinearEquiv.symm_apply_apply,map_smul,smul_eq_mul]
    rw [hc] at hi ⊢
    simpa [u] using inv_mul_cancel₀ hi

end TateToHodge.GenericFrame
