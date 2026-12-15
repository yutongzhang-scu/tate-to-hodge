import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Pi

/-! # The filtered total complex of a first quadrant double complex

We keep cochains in the full product and impose support on one diagonal.
The total differential is the horizontal differential plus the vertical
differential with sign (-1)^i. This convention allows degree zero and
the two axes to be treated without introducing negative indices.
-/
noncomputable section
namespace TateToHodge.DeRham

structure DoubleComplex where
  M : ℕ → ℕ → Type
  [add : ∀ i j, AddCommGroup (M i j)]
  [mod : ∀ i j, Module ℂ (M i j)]
  h : ∀ i j, M i j →ₗ[ℂ] M (i+1) j
  v : ∀ i j, M i j →ₗ[ℂ] M i (j+1)
  hh : ∀ i j z, h (i+1) j (h i j z) = 0
  vv : ∀ i j z, v i (j+1) (v i j z) = 0
  commute : ∀ i j z, h i (j+1) (v i j z) = v (i+1) j (h i j z)

attribute [instance] DoubleComplex.add DoubleComplex.mod

namespace DoubleComplex
variable (c : DoubleComplex)
abbrev All := ∀ i j, c.M i j

def horizontal (x : c.All) : c.All
  | 0, _ => 0
  | i+1, j => c.h i j (x i j)

def vertical (x : c.All) : c.All
  | _, 0 => 0
  | i, j+1 => (-1:ℂ)^i • c.v i j (x i j)

def total : c.All →ₗ[ℂ] c.All where
  toFun x := c.horizontal x + c.vertical x
  map_add' x y := by
    funext i j
    cases i <;> cases j <;> simp [horizontal,vertical,map_add,smul_add,add_add_add_comm]
  map_smul' a x := by
    funext i j
    cases i <;> cases j <;> simp [horizontal,vertical,map_smul,smul_add,smul_comm _ a]

theorem square (x : c.All) : c.total (c.total x) = 0 := by
  funext i j
  change (c.horizontal (c.horizontal x + c.vertical x) i j +
    c.vertical (c.horizontal x + c.vertical x) i j) = 0
  cases i with
  | zero =>
    cases j with
    | zero => simp [horizontal,vertical]
    | succ j => cases j <;> simp [horizontal,vertical,c.vv]
  | succ i =>
    cases j with
    | zero => cases i <;> simp [horizontal,vertical,c.hh]
    | succ j =>
      have he : c.h i (j+1) (c.horizontal x i (j+1)) = 0 := by
        cases i <;> simp [horizontal,c.hh]
      have hv : c.v (i+1) j (c.vertical x (i+1) j) = 0 := by
        cases j <;> simp [vertical,c.vv]
      change c.h i (j+1) (c.horizontal x i (j+1) + (-1:ℂ)^i • c.v i j (x i j)) +
        (-1:ℂ)^(i+1) • c.v (i+1) j (c.h i j (x i j) + c.vertical x (i+1) j) = 0
      simp only [map_add,he,hv,map_smul,zero_add,add_zero,c.commute]
      rw [pow_succ,mul_neg_one,neg_smul,add_neg_cancel]

def diagonal (n : ℕ) : Submodule ℂ c.All where
  carrier := {x | ∀ i j, i+j ≠ n → x i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' hx hy i j h := by simp [hx i j h,hy i j h]
  smul_mem' a x hx i j h := by simp [hx i j h]

theorem raises {n : ℕ} {x : c.All} (hx : x ∈ c.diagonal n) : c.total x ∈ c.diagonal (n+1) := by
  intro i j hij
  change c.horizontal x i j + c.vertical x i j = 0
  have h : ∀ i j, i+j ≠ n → x i j = 0 := hx
  have he : c.horizontal x i j = 0 := by
    cases i with
    | zero => rfl
    | succ i => simp only [horizontal,h i j (by omega),map_zero]
  rw [he,zero_add]
  cases j with
  | zero => rfl
  | succ j => simp only [vertical,h i j (by omega),map_zero,smul_zero]

def cutoff (l : ℤ) : Submodule ℂ c.All where
  carrier := {x | ∀ i j : ℕ, (j:ℤ) < l → x i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' hx hy i j h := by simp [hx i j h,hy i j h]
  smul_mem' a x hx i j h := by simp [hx i j h]

theorem preserves {l : ℤ} {x : c.All} (hx : x ∈ c.cutoff l) : c.total x ∈ c.cutoff l := by
  intro i j hj
  change c.horizontal x i j + c.vertical x i j = 0
  have h : ∀ i j : ℕ, (j:ℤ) < l → x i j = 0 := hx
  have he : c.horizontal x i j = 0 := by
    cases i with
    | zero => rfl
    | succ i => simp only [horizontal,h i j (by omega),map_zero]
  rw [he,zero_add]
  cases j with
  | zero => rfl
  | succ j => simp only [vertical,h i j (by omega),map_zero,smul_zero]

def cycles (n : ℕ) : Submodule ℂ c.All := c.diagonal n ⊓ LinearMap.ker c.total

def boundaries (n : ℕ) : Submodule ℂ (c.cycles n) :=
  (LinearMap.range c.total).comap (c.cycles n).subtype

abbrev H (n : ℕ) := ↥(c.cycles n) ⧸ c.boundaries n

/-- Projection of an unrestricted cochain onto one homogeneous degree. -/
def project (n : ℕ) (x : c.All) : c.All :=
  fun i j => if i+j = n then x i j else 0

theorem project_mem (n : ℕ) (x : c.All) : c.project n x ∈ c.diagonal n :=
  fun _ _ h => if_neg h

theorem project_eq {n : ℕ} {x : c.All} (hx : x ∈ c.diagonal n) : c.project n x = x := by
  funext i j
  by_cases h : i+j = n
  · exact if_pos h
  · exact (if_neg h).trans (hx i j h).symm

theorem project_zero (x : c.All) : c.project 0 (c.total x) = 0 := by
  funext i j
  change (if i+j = 0 then c.horizontal x i j + c.vertical x i j else 0) = 0
  cases i <;> cases j <;> simp [horizontal,vertical]

theorem project_succ (n : ℕ) (x : c.All) :
    c.project (n+1) (c.total x) = c.total (c.project n x) := by
  funext i j
  change (if i+j = n+1 then c.horizontal x i j + c.vertical x i j else 0) =
    c.horizontal (c.project n x) i j + c.vertical (c.project n x) i j
  cases i <;> cases j <;>
    simp only [horizontal,vertical,project] <;>
    split_ifs <;> first | rfl | omega | simp

theorem boundaries_zero : c.boundaries 0 = ⊥ := by
  apply bot_unique
  rintro z ⟨x,hx⟩
  change c.total x = z.val at hx
  have he := c.project_zero x
  rw [hx, c.project_eq z.property.1] at he
  exact Subtype.ext he

theorem exact_cycle {n : ℕ} {x : c.All} (hx : x ∈ c.diagonal n) :
    c.total x ∈ c.cycles (n+1) := ⟨c.raises hx,c.square x⟩

/-- Computing the image in the full product gives exactly the usual
boundaries from the preceding homogeneous degree. -/
theorem boundary_succ_iff (n : ℕ) (z : c.cycles (n+1)) :
    z ∈ c.boundaries (n+1) ↔ ∃ x ∈ c.diagonal n, c.total x = z.val := by
  constructor
  · rintro ⟨x,hx⟩
    change c.total x = z.val at hx
    exact ⟨c.project n x,c.project_mem n x,by rw [← c.project_succ,hx,c.project_eq z.property.1]⟩
  · rintro ⟨x,_,he⟩
    exact ⟨x,he⟩

/-- The filtration on cohomology is the image of closed cochains
whose differential-form components below l vanish. -/
def filtration (n : ℕ) (l : ℤ) : Submodule ℂ (c.H n) :=
  ((c.cutoff l).comap (c.cycles n).subtype).map (c.boundaries n).mkQ

theorem antitone (n : ℕ) : Antitone (c.filtration n) := by
  intro a b hab
  apply Submodule.map_mono
  apply Submodule.comap_mono
  exact fun _ hx i j h => hx i j (h.trans_le hab)

theorem exhaustive (n : ℕ) {l : ℤ} (hl : l ≤ 0) : c.filtration n l = ⊤ := by
  apply top_unique
  intro z _
  obtain ⟨x,rfl⟩ := (c.boundaries n).mkQ_surjective z
  exact ⟨x,fun _ j h => (by omega : False).elim,rfl⟩

theorem separated (n : ℕ) {l : ℤ} (hl : n < l) : c.filtration n l = ⊥ := by
  apply bot_unique
  rintro _ ⟨x,hx,rfl⟩
  have h : x = 0 := by
    apply Subtype.ext
    funext i j
    by_cases ht : i+j = n
    · exact hx i j (by omega)
    · exact x.property.1 i j ht
  rw [h,map_zero]
  exact Submodule.zero_mem _

end DoubleComplex
end TateToHodge.DeRham
