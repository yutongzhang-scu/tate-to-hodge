import TateToHodge.MarkedFlags
/-! # Adding the unit object to a marked variation

The new Betti basis, real structure and opposed flag are constructed
on the orthogonal coordinate space. The final basis vector is the unit.
-/
noncomputable section
namespace TateToHodge.Augment
open Module Semilinear GenericFrame

variable {r : ℕ} {U : Type} [AddCommGroup U] [Module ℂ U]
    (b : Basis (Fin r) ℂ U)

abbrev W (r : ℕ) := EuclideanSpace ℂ (Fin (r+1))

theorem dimension (r : ℕ) : finrank ℂ (W r) = r+1 := by
  rw [finrank_euclideanSpace,Fintype.card_fin]

def bW (r : ℕ) := (EuclideanSpace.basisFun (Fin (r+1)) ℂ).toBasis

def enlarged {K V : Type} [CommRing K] [AddCommGroup V] [Module K V]
    (b : Basis (Fin r) K V) : Basis (Fin (r+1)) K (V × K) :=
  (b.prod (Basis.singleton (Fin 1) K)).reindex finSumFinEquiv

theorem inl {K V : Type} [CommRing K] [AddCommGroup V] [Module K V]
    (c : Basis (Fin r) K V) (j : Fin r) :
    enlarged c (finSumFinEquiv (.inl j)) = (c j,0) := by
  rw [enlarged,Basis.reindex_apply,Equiv.symm_apply_apply]
  exact Prod.ext (Basis.prod_apply_inl_fst _ _ _) (Basis.prod_apply_inl_snd _ _ _)

theorem inr {K V : Type} [CommRing K] [AddCommGroup V] [Module K V]
    (c : Basis (Fin r) K V) (j : Fin 1) :
    enlarged c (finSumFinEquiv (.inr j)) = (0,1) := by
  rw [enlarged,Basis.reindex_apply,Equiv.symm_apply_apply]
  exact Prod.ext (Basis.prod_apply_inr_fst _ _ _)
    ((Basis.prod_apply_inr_snd _ _ _).trans (Basis.singleton_apply _ _ _))

def mark : W r ≃ₗ[ℂ] (U × ℂ) :=
  (bW r).equivFun.trans (enlarged b).equivFun.symm

theorem to_basis (j : Fin (r+1)) : mark b (bW r j) = enlarged b j := by
  apply (enlarged b).equivFun.injective
  rw [mark,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  ext i
  rw [Basis.equivFun_self,Basis.equivFun_self]

structure Hodge (b : Basis (Fin r) ℂ U) where
  conj : U →ₗ⋆[ℂ] U
  invol : Function.Involutive conj
  real : ∀ j, conj (b j) = b j
  depth : ℕ
  F : ℤ → Submodule ℂ U
  bounds : Range F (-(depth:ℤ)) depth
  opposed : ∀ i ∈ Finset.range depth,
    F ((i:ℤ)+1) ⊔ (F (-(i:ℤ))).map conj = ⊤

variable {b} (h : Hodge b)

namespace Hodge
def conjProd : (U × ℂ) →ₗ⋆[ℂ] (U × ℂ) where
  toFun u := (h.conj u.1,star u.2)
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp [mul_comm]

def conjugate : W r →ₗ⋆[ℂ] W r :=
  (mark b).symm.toLinearMap.comp (h.conjProd.comp (mark b).toLinearMap)

theorem conj_mark (x : W r) :
    mark b (h.conjugate x) = (h.conj (mark b x).1,star (mark b x).2) := by
  change mark b ((mark b).symm _) = _
  rw [LinearEquiv.apply_symm_apply]; rfl

theorem involutive : Function.Involutive h.conjugate := by
  intro x
  apply (mark b).injective
  rw [conj_mark,conj_mark]
  exact Prod.ext (h.invol _) (star_star _)

theorem basis_real (j : Fin (r+1)) : h.conjugate (bW r j) = bW r j := by
  apply (mark b).injective
  rw [conj_mark,to_basis]
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective j
  cases i with
  | inl i => rw [inl]; simp [h.real]
  | inr i => rw [inr]; simp

theorem continuous : Continuous h.conjugate := by
  let f : W r →ₗ[ℝ] W r := {
    toFun := h.conjugate
    map_add' := map_add _
    map_smul' := by
      intro c x
      rw [← Complex.coe_smul, map_smulₛₗ]
      simp }
  exact f.continuous_of_finiteDimensional

def Fplus (j : ℤ) : Submodule ℂ (W r) :=
  ((h.F j).prod (if j ≤ 0 then ⊤ else ⊥ : Submodule ℂ ℂ)).comap (mark b).toLinearMap

theorem mem (j : ℤ) (x : W r) :
    x ∈ h.Fplus j ↔ (mark b x).1 ∈ h.F j ∧ (0 < j → (mark b x).2 = 0) := by
  change (mark b x).1 ∈ h.F j ∧ (mark b x).2 ∈
    (if j ≤ 0 then ⊤ else ⊥ : Submodule ℂ ℂ) ↔ _
  by_cases hj : j ≤ 0
  · simp [hj,not_lt.mpr hj]
  · simp [hj,lt_of_not_ge hj]

theorem range : Range h.Fplus (-(h.depth:ℤ)) h.depth := by
  refine ⟨?_,?_,?_⟩
  · intro i j hij x hx
    rw [mem] at hx ⊢
    exact ⟨h.bounds.1 hij hx.1,fun hi => hx.2 (hi.trans_le hij)⟩
  · intro j hj
    apply top_unique
    intro x _
    simp [mem,h.bounds.2.1 _ hj,show ¬ 0 < j by omega]
  · intro j hj
    apply bot_unique
    intro x hx
    rw [mem,h.bounds.2.2 _ hj] at hx
    exact (mark b).map_eq_zero_iff.mp (Prod.ext hx.1 (hx.2 (by omega)))

theorem opposite (i : ℕ) (hi : i ∈ Finset.range h.depth) :
    h.Fplus ((i:ℤ)+1) ⊔ (h.Fplus (-(i:ℤ))).map h.conjugate = ⊤ := by
  apply top_unique
  intro x _
  have hx : (mark b x).1 ∈ h.F ((i:ℤ)+1) ⊔ (h.F (-(i:ℤ))).map h.conj := by
    rw [h.opposed i hi]; trivial
  obtain ⟨a,ha,_,⟨c,hc,rfl⟩,he⟩ := Submodule.mem_sup.mp hx
  let u := (mark b).symm (a,0)
  let v := (mark b).symm (c,star (mark b x).2)
  refine Submodule.mem_sup.mpr ⟨u,?_,_,⟨v,?_,rfl⟩,?_⟩
  · simp [mem,u,ha]
  · simp [mem,v]; exact hc
  · apply (mark b).injective
    rw [map_add,conj_mark]
    exact Prod.ext (by simp [u,v,he]) (by simp [u,v])

def flag : ResidueGrid.Flag (W r) where
  scalarMap := starRingEnd ℂ
  scalarMap_surjective := inferInstance
  conjugation := h.conjugate
  conjugation_involutive := h.involutive
  depth := h.depth
  filtration := h.Fplus
  opposed := h.opposite

theorem first (x : W r) :
    x ∈ h.flag.filtration 1 ↔ mark b x ∈ MarkedFlags.first (h.F 1) := by
  change x ∈ h.Fplus 1 ↔ _
  simp [mem,MarkedFlags.first]

end Hodge
end TateToHodge.Augment
