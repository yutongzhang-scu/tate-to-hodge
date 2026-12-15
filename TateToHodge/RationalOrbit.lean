import TateToHodge.Saturation
import TateToHodge.KernelHeight
import Mathlib.RingTheory.Localization.Module

/-! # The common rational row space of Mon 6.1

A rational span has the same rank over any extension field.
Membership of a rational row can be tested in that extension.
In particular the original row and the integral kernel are tested
using the same coordinates over ℂ and over the dyadic field.
-/
noncomputable section
namespace TateToHodge.RationalOrbit
open Module Submodule Set

variable {r : ℕ} {K : Type} [Field K] [Algebra ℚ K]

abbrev Row (r : ℕ) (K : Type) := Fin r → K

def extend (K : Type) [Field K] [Algebra ℚ K] : Row r ℚ →ₗ[ℚ] Row r K where
  toFun f i := algebraMap ℚ K (f i)
  map_add' x y := funext fun i => map_add _ _ _
  map_smul' a x := by
    ext i
    simp only [Pi.smul_apply,smul_eq_mul,map_mul,RingHom.id_apply,Algebra.smul_def]

def over (K : Type) [Field K] [Algebra ℚ K] (D : Submodule ℚ (Row r ℚ)) :=
  span K (extend K (r := r) '' (D : Set (Row r ℚ)))

def extendForm (K : Type) [Field K] [Algebra ℚ K] (f : Dual ℚ (Row r ℚ)) :
    Dual K (Row r K) :=
  (Pi.basisFun K (Fin r)).constr K
    (fun i => algebraMap ℚ K (f (Pi.basisFun ℚ (Fin r) i)))

theorem on_row (f : Dual ℚ (Row r ℚ)) (x : Row r ℚ) :
    extendForm K f (extend K x) = algebraMap ℚ K (f x) := by
  let a := Pi.basisFun ℚ (Fin r)
  let b := Pi.basisFun K (Fin r)
  calc
    _ = extendForm K f (∑ i, b.repr (extend K x) i • b i) :=
      congrArg _ (b.sum_repr _).symm
    _ = algebraMap ℚ K (f (∑ i, a.repr x i • a i)) := by
      simp only [a,b,Pi.basisFun_repr,map_sum,map_smul,extendForm,Basis.constr_basis,
        smul_eq_mul,map_mul]
      rfl
    _ = _ := by rw [a.sum_repr]

variable (D : Submodule ℚ (Row r ℚ))

theorem rank (K : Type) [Field K] [Algebra ℚ K] :
    finrank K (over K D) = finrank ℚ D := by
  let b := Module.finBasis ℚ D
  let u := fun i => extend K (b i).val
  have hl : LinearIndependent K u := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    obtain ⟨f,hf⟩ := (b.coord i).exists_extend
    have h (j) : extendForm K f (u j) = if j = i then 1 else 0 := by
      have he : f (b j).val = b.coord i (b j) := LinearMap.congr_fun hf _
      rw [show u j = extend K (b j).val from rfl,on_row,he]
      simp [Finsupp.single_apply]
    have hm := congrArg (extendForm K f) hc
    simpa only [map_sum,map_smul,h,smul_ite,smul_eq_mul,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,if_true,map_zero] using hm
  have hs : over K D = span K (range u) := by
    refine le_antisymm (span_le.mpr ?_) (span_mono ?_)
    · rintro _ ⟨x,hx,rfl⟩
      let y : D := ⟨x,hx⟩
      have hy : extend K x = ∑ i, b.repr y i • u i := by
        simpa only [map_sum,map_smul,LinearMap.comp_apply] using
          (congrArg ((extend K).comp D.subtype) (b.sum_repr y)).symm
      rw [hy]
      exact Submodule.sum_mem _ fun i _ =>
        (span K (range u)).smul_of_tower_mem _ (subset_span (mem_range_self i))
    · rintro _ ⟨i,rfl⟩
      exact ⟨_,(b i).property,rfl⟩
  rw [hs,finrank_span_eq_card hl,Fintype.card_fin]

theorem spans (K : Type) [Field K] [Algebra ℚ K] (s : Set (Row r ℚ)) :
    over K (span ℚ s) = span K (extend K '' s) := by
  refine le_antisymm (span_le.mpr ?_) (span_mono (image_mono subset_span))
  rintro _ ⟨x,hx,rfl⟩
  induction hx using Submodule.span_induction with
  | mem x hx => exact subset_span (mem_image_of_mem _ hx)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ a b => rw [map_add]; exact add_mem a b
  | smul c x _ h => rw [map_smul]; exact Submodule.smul_of_tower_mem _ _ h

theorem reflect (K : Type) [Field K] [Algebra ℚ K] (x : Row r ℚ) :
    extend K x ∈ over K D ↔ x ∈ D := by
  refine ⟨fun h => ?_,fun h => subset_span (mem_image_of_mem _ h)⟩
  let T := insert x (D : Set (Row r ℚ))
  have he : over K (span ℚ T) = over K D := by
    unfold T
    rw [spans,image_insert_eq]
    exact span_insert_eq_span (s := extend K '' (D : Set (Row r ℚ))) h
  have hs : D = span ℚ T := by
    apply eq_of_le_of_finrank_eq
    · exact fun y hy => subset_span (mem_insert_of_mem _ hy)
    · rw [← rank D K,← rank (span ℚ T) K,he]
  rw [hs]
  exact subset_span (mem_insert _ _)

variable {W : Type} [AddCommGroup W] [Module ℂ W] (b : Basis (Fin r) ℂ W)

def betti := (over ℂ D).map ((b.constr ℂ : Row r ℂ ≃ₗ[ℂ] Dual ℂ W).toLinearMap)

theorem codim [FiniteDimensional ℂ W] :
    finrank ℂ (W ⧸ (betti D b).dualCoannihilator) = finrank ℚ D := by
  have hm := (betti D b).dualCoannihilator.finrank_quotient_add_finrank
  have hn := Subspace.finrank_add_finrank_dualCoannihilator_eq (betti D b)
  have hu := Nat.add_right_cancel (hm.trans hn.symm)
  rw [hu,betti,LinearEquiv.finrank_map_eq,rank]

theorem member {e : W →ₗ[ℂ] ℂ} (z : Fin r → ℤ)
    (hz : ∀ i, e (b i) = (z i : ℂ))
    (he : (fun i => (z i : ℚ_[2])) ∈ over ℚ_[2] D) : e ∈ betti D b := by
  let a : Row r ℚ := fun i => z i
  have h₂ : extend ℚ_[2] a = fun i => (z i : ℚ_[2]) := by
    funext i
    exact map_intCast (algebraMap ℚ ℚ_[2]) (z i)
  have hr := (reflect D ℚ_[2] a).mp (h₂.symm ▸ he)
  refine ⟨extend ℂ a,(reflect _ _ _).mpr hr,?_⟩
  apply b.ext
  intro i
  change b.constr ℂ (extend ℂ a) (b i) = _
  rw [Basis.constr_basis,hz]
  exact map_intCast (algebraMap ℚ ℂ) (z i)

def Small (K : ℕ → ℝ) (A : ℕ → Submodule ℚ (Row r ℚ)) :=
  ∃ u : ℕ → ℕ, Dyadic.Subpower K u ∧ ∀ i, ∃ f : Fin r → Row r ℚ,
    span ℚ (range f) = A i ∧ ∀ j l, ∃ (z : ℤ) (d : ℕ),
      |z| ≤ u i ∧ 0 < d ∧ d ≤ u i ∧ f j l = (z:ℚ) / d

theorem small_rows {K : ℕ → ℝ} {A : ℕ → Submodule ℚ (Row r ℚ)} (h : Small K A) :
    KernelHeight.SmallRows b K (fun i => betti (A i) b) := by
  obtain ⟨u,hu,hf⟩ := h
  refine ⟨u,hu,fun i => ?_⟩
  obtain ⟨f,he,hr⟩ := hf i
  let g : Fin r → Dual ℂ W := fun j => b.constr ℂ (extend ℂ (f j))
  refine ⟨g,?_,fun j l => ?_⟩
  · change span ℂ (range g) = betti (A i) b
    rw [betti,← he,spans,Submodule.map_span,← Set.range_comp,← Set.range_comp]
    rfl
  · obtain ⟨z,m,hz,hm,hle,h⟩ := hr j l
    refine ⟨z,m,hz,hm,hle,?_⟩
    rw [show g j = b.constr ℂ (extend ℂ (f j)) from rfl,Basis.constr_basis]
    change algebraMap ℚ ℂ (f j l) = _
    rw [h,map_div₀,map_intCast,map_natCast]

end TateToHodge.RationalOrbit
