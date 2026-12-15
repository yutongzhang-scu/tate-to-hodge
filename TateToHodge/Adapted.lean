import TateToHodge.QuotientLowerBound
import Mathlib.LinearAlgebra.Projection

/-! # A lift of a finite filtration transverse to the limiting kernel
The complement is constructed in increasing order of the subspaces.
No rationality or Hodge-substructure hypothesis on the kernel is used.
-/
namespace TateToHodge.Adapted
open Submodule Module Finset
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem extend (P B G : Submodule K V) (h : Disjoint P B) (pg : P ≤ G) :
    ∃ Q : Submodule K V, P ≤ Q ∧ Q ≤ G ∧ Disjoint Q B ∧ G ≤ (G ⊓ Q) ⊔ B := by
  obtain ⟨C,hc⟩ := ((P ⊔ B) ⊓ G : Submodule K V).exists_isCompl
  let D := C ⊓ G
  have hd : Disjoint D (P ⊔ B) := by
    rw [disjoint_iff, show D = C ⊓ G from rfl, inf_assoc, inf_comm G]
    exact hc.disjoint.symm.eq_bot
  have hg : G = ((P ⊔ B) ⊓ G) ⊔ D := by
    unfold D
    rw [← sup_inf_assoc_of_le C inf_le_right, hc.sup_eq_top, top_inf_eq]
  refine ⟨P ⊔ D,le_sup_left,sup_le pg inf_le_right,?_,?_⟩
  · apply disjoint_def.mpr
    intro x hx hb
    obtain ⟨p,hp,d,hd',rfl⟩ := mem_sup.mp hx
    have dz : d = 0 := disjoint_def.mp hd d hd' (by
      exact mem_sup.mpr ⟨-p,P.neg_mem hp,p+d,hb,neg_add_cancel_left p d⟩)
    rw [dz,add_zero] at hb ⊢
    exact disjoint_def.mp h p hp hb
  · intro x hx
    rw [hg] at hx
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_sup.mp hx
    obtain ⟨p,hp,b,hb,rfl⟩ := mem_sup.mp (show y ∈ P ⊔ B from hy.1)
    have hpg : p ∈ G := pg hp
    exact mem_sup.mpr ⟨p+z, ⟨G.add_mem hpg hz.2,mem_sup.mpr ⟨p,hp,z,hz,rfl⟩⟩,
      b,hb,by rw [add_right_comm]⟩

theorem finite_steps (G : ℤ → Submodule K V) (anti : Antitone G)
    (B : Submodule K V) (J : Finset ℤ) :
    ∃ P : Submodule K V, Disjoint P B ∧
      (∀ i, (∀ j ∈ J, i ≤ j) → P ≤ G i) ∧
      ∀ j ∈ J, G j ≤ (G j ⊓ P) ⊔ B := by
  induction J using Finset.induction_on_min with
  | h0 => exact ⟨⊥,disjoint_bot_left,fun _ _ => bot_le,by simp⟩
  | step a s ha ih =>
    obtain ⟨P,hp,hle,hg⟩ := ih
    obtain ⟨Q,hq,hqa,hd,hstep⟩ :=
      extend P B (G a) hp (hle a (fun j hj => (ha j hj).le))
    refine ⟨Q,hd,fun i hi => hqa.trans (anti (hi a (mem_insert_self _ _))),?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact hstep
    · exact (hg j hj).trans (sup_le_sup_right (inf_le_inf_left _ hq) _)

theorem complement (G : ℤ → Submodule K V) (anti : Antitone G)
    (B : Submodule K V) (J : Finset ℤ) :
    ∃ P : Submodule K V, IsCompl P B ∧
      ∀ j ∈ J, (G j ⊓ P : Submodule K V).map B.mkQ = (G j).map B.mkQ := by
  obtain ⟨P,hp,_,hg⟩ := finite_steps G anti B J
  obtain ⟨Q,hq,_,hd,ht⟩ := extend P B ⊤ hp le_top
  rw [top_inf_eq] at ht
  refine ⟨Q,⟨hd,codisjoint_iff.mpr (top_unique ht)⟩,?_⟩
  intro j hj
  apply le_antisymm (map_mono inf_le_left)
  rw [map_le_iff_le_comap, comap_map_eq, ker_mkQ]
  exact (hg j hj).trans (sup_le_sup_right (inf_le_inf_left _ hq) _)

def shorten (G : ℤ → Submodule K V) (P : Submodule K V) (N : ℕ) (j : ℤ) :
    Submodule K V := if j ≤ -(N : ℤ) then ⊤ else G j ⊓ P

theorem shorten_le (G : ℤ → Submodule K V) (P : Submodule K V) (N : ℕ)
    (low : ∀ j ≤ -(N : ℤ), G j = ⊤) (j : ℤ) :
    shorten G P N j ≤ G j := by
  unfold shorten
  split
  · rename_i h
    rw [low _ h]
  · exact inf_le_left

theorem shorten_anti (G : ℤ → Submodule K V) (P : Submodule K V) (N : ℕ)
    (anti : Antitone G) : Antitone (shorten G P N) := by
  intro i j hij
  by_cases h : i ≤ -(N : ℤ)
  · simp [shorten,h]
  · have hn : ¬ j ≤ -(N : ℤ) := by omega
    simp only [shorten, if_neg h, if_neg hn]
    exact inf_le_inf_right _ (anti hij)

theorem lift (G : ℤ → Submodule K V) (anti : Antitone G)
    (B : Submodule K V) (N : ℕ) (low : ∀ j ≤ -(N : ℤ), G j = ⊤) :
    ∃ P : Submodule K V, IsCompl P B ∧
      (∀ j, shorten G P N j ≤ G j) ∧ Antitone (shorten G P N) ∧
      ∀ j ∈ Icc (1 - (N : ℤ)) (N : ℤ),
        (shorten G P N j).map B.mkQ = (G j).map B.mkQ := by
  obtain ⟨P,hp,hg⟩ := complement G anti B (Icc (1 - (N : ℤ)) (N : ℤ))
  refine ⟨P,hp,shorten_le _ _ _ low,shorten_anti _ _ _ anti,?_⟩
  intro j hj
  have hn := (mem_Icc.mp hj).1
  rw [shorten,if_neg (by omega)]
  exact hg j hj

/-- Obstruction to transversality is open away from a zero determinant.
The algebraic part needed for a moving kernel is just injectivity on P. -/
theorem moving_image [FiniteDimensional K V] {P : Submodule K V}
    (B B' : Submodule K V) (h : Disjoint P B) (h' : Disjoint P B')
    (D : Submodule K V) (hd : D ≤ P) :
    finrank K (D.map B.mkQ) = finrank K (D.map B'.mkQ) := by
  have aux (U : Submodule K V) (hu : Disjoint P U) :
      finrank K (D.map U.mkQ) = finrank K D := by
    have hsu := D.finrank_sup_add_finrank_inf_eq U
    have he := Difference.image_dimension U D
    rw [(hu.mono_left hd).eq_bot,finrank_bot] at hsu
    omega
  rw [aux B h,aux B' h']

end TateToHodge.Adapted
