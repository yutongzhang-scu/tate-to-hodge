import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Algebraic differential forms by generators and relations

A symbol (a,f) stands for a df₀ ∧ ... ∧ dfₙ₋₁. We use the free complex
vector space, imposing linearity in the coefficient, additivity, the
Leibniz rule, differentials of constants and alternation. The relations
are closed under exterior differentiation. This is the differential
presentation of the exterior algebra of the Kähler differentials over ℂ.
-/
noncomputable section
namespace TateToHodge.DeRham
open Finsupp Function
variable {A B C : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    [CommRing C] [Algebra ℂ C] {n : ℕ}

abbrev Raw (A : Type) (n : ℕ) := (A × (Fin n → A)) →₀ ℂ
def symb (a : A) (f : Fin n → A) : Raw A n := single (a,f) 1

def diff (n : ℕ) : Raw A n →ₗ[ℂ] Raw A (n+1) :=
  lmapDomain ℂ ℂ (fun s => (1,Fin.cons s.1 s.2))

omit [Algebra ℂ A] in
theorem diff_symb (a : A) (f : Fin n → A) :
    diff n (symb a f) = symb 1 (Fin.cons a f) := by
  simp only [symb,diff,lmapDomain_apply,mapDomain_single]

inductive Rel (A : Type) [CommRing A] [Algebra ℂ A] : ∀ {n}, Raw A n → Prop
| add {n} (a b : A) (f : Fin n → A) :
    Rel A (symb (a+b) f - symb a f - symb b f)
| scalar {n} (c : ℂ) (a : A) (f : Fin n → A) :
    Rel A (symb (c • a) f - c • symb a f)
| plus {n} (a : A) (f : Fin n → A) (i : Fin n) (x y : A) :
    Rel A (symb a (update f i (x+y)) - symb a (update f i x) - symb a (update f i y))
| product {n} (a : A) (f : Fin n → A) (i : Fin n) (x y : A) :
    Rel A (symb a (update f i (x*y)) - symb (a*x) (update f i y) - symb (a*y) (update f i x))
| constant {n} (a : A) (f : Fin n → A) (i : Fin n) (x : ℂ) :
    Rel A (symb a (update f i (algebraMap ℂ A x)))
| alternate {n} (a : A) (f : Fin n → A) (i j : Fin n) (ne : i ≠ j) (h : f i = f j) :
    Rel A (symb a f)
| exterior {n} {w : Raw A n} : Rel A w → Rel A (diff n w)

def rel (A : Type) [CommRing A] [Algebra ℂ A] (n : ℕ) : Submodule ℂ (Raw A n) :=
  Submodule.span ℂ {w | Rel A w}

abbrev Form (A : Type) [CommRing A] [Algebra ℂ A] (n : ℕ) := Raw A n ⧸ rel A n

def d (n : ℕ) : Form A n →ₗ[ℂ] Form A (n+1) :=
  (rel A n).mapQ (rel A (n+1)) (diff n) (by
    apply Submodule.span_le.mpr
    intro w hw
    exact Submodule.subset_span (Rel.exterior hw))

def restrictRaw (φ : A →ₐ[ℂ] B) (n : ℕ) : Raw A n →ₗ[ℂ] Raw B n :=
  lmapDomain ℂ ℂ (fun s => (φ s.1,φ ∘ s.2))

theorem res_symb (φ : A →ₐ[ℂ] B) (a : A) (f : Fin n → A) :
    restrictRaw φ n (symb a f) = symb (φ a) (φ ∘ f) := by
  simp only [symb,restrictRaw,lmapDomain_apply,mapDomain_single]

theorem natural_raw (φ : A →ₐ[ℂ] B) (z : Raw A n) :
    restrictRaw φ (n+1) (diff n z) = diff n (restrictRaw φ n z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single s c =>
    have he : (φ ∘ Fin.cons s.1 s.2 : Fin (n+1) → B) = Fin.cons (φ s.1) (φ ∘ s.2) := by
      funext i
      cases i using Fin.cases <;> simp
    simp only [restrictRaw,diff,lmapDomain_apply,mapDomain_single,map_one,he]

theorem rel_map (φ : A →ₐ[ℂ] B) {w : Raw A n} (h : Rel A w) : Rel B (restrictRaw φ n w) := by
  induction h with
  | add a b f => simp only [map_sub,res_symb,map_add]; exact .add _ _ _
  | scalar c a f => simp only [map_sub,map_smul,res_symb]; exact .scalar _ _ _
  | plus a f i x y => simp only [map_sub,res_symb,comp_update,map_add]; exact .plus _ _ _ _ _
  | product a f i x y =>
    simp only [map_sub,res_symb,comp_update,map_mul]; exact .product _ _ _ _ _
  | constant a f i x =>
    rw [res_symb,comp_update,φ.commutes]; exact .constant _ _ _ _
  | alternate a f i j ne h => rw [res_symb]; exact .alternate _ _ i j ne (congrArg φ h)
  | exterior h ih => rw [natural_raw]; exact .exterior ih

def res (φ : A →ₐ[ℂ] B) (n : ℕ) : Form A n →ₗ[ℂ] Form B n :=
  (rel A n).mapQ (rel B n) (restrictRaw φ n) (by
    apply Submodule.span_le.mpr
    intro w hw
    exact Submodule.subset_span (rel_map φ hw))

theorem natural (φ : A →ₐ[ℂ] B) (z : Form A n) :
    res φ (n+1) (d n z) = d n (res φ n z) := by
  obtain ⟨x,rfl⟩ := (rel A n).mkQ_surjective z
  exact congrArg (rel B (n+1)).mkQ (natural_raw φ x)

theorem res_id (z : Form A n) : res (AlgHom.id ℂ A) n z = z := by
  obtain ⟨x,rfl⟩ := (rel A n).mkQ_surjective z
  apply congrArg (rel A n).mkQ (a₁ := restrictRaw (AlgHom.id ℂ A) n x)
  induction x using Finsupp.induction_linear with
  | zero => exact map_zero _
  | add x y hx hy => rw [map_add,hx,hy]
  | single s c => simp only [restrictRaw,lmapDomain_apply,mapDomain_single]; rfl

theorem res_comp (φ : A →ₐ[ℂ] B) (ψ : B →ₐ[ℂ] C) (z : Form A n) :
    res ψ n (res φ n z) = res (ψ.comp φ) n z := by
  obtain ⟨x,rfl⟩ := (rel A n).mkQ_surjective z
  change (rel C n).mkQ (restrictRaw ψ n (restrictRaw φ n x)) =
    (rel C n).mkQ (restrictRaw (ψ.comp φ) n x)
  apply congrArg (rel C n).mkQ
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single s c => simp only [restrictRaw,lmapDomain_apply,mapDomain_single]; rfl

theorem square (z : Form A n) : d (n+1) (d n z) = 0 := by
  obtain ⟨x,rfl⟩ := (rel A n).mkQ_surjective z
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy,add_zero]
  | single s c =>
    have he : single s c = c • symb s.1 s.2 := by simp [symb,Finsupp.smul_single]
    rw [he,map_smul,map_smul,map_smul]
    suffices d (n+1) (d n ((rel A n).mkQ (symb s.1 s.2))) = 0 by rw [this,smul_zero]
    change Submodule.Quotient.mk (diff (n+1) (diff n (symb s.1 s.2))) = (0 : Form A (n+2))
    rw [diff_symb,diff_symb,Submodule.Quotient.mk_eq_zero]
    apply Submodule.subset_span
    let g : Fin (n+2) → A := Fin.cons 1 (Fin.cons s.1 s.2)
    have h : update g 0 (algebraMap ℂ A 1) = g := by
      rw [map_one,show (1:A) = g 0 by simp [g],update_eq_self]
    have hc := Rel.constant (1:A) g 0 1
    rw [h] at hc
    exact hc

end TateToHodge.DeRham
