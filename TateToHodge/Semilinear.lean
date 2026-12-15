import TateToHodge.Bands
import TateToHodge.Difference

/-!
# Opposedness and the Hodge index on a quotient

The scalar automorphism can be complex conjugation. The map on the vector
space need only be semilinear and involutive.
-/

namespace TateToHodge.Semilinear

open Module Finset

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {σ : K →+* K} [RingHomSurjective σ]
variable [FiniteDimensional K V]

/-- The image of a basis generates the image subspace. -/
theorem finrank_map_le (c : V →ₛₗ[σ] V) (P : Submodule K V) :
    finrank K (P.map c) ≤ finrank K P := by
  let b := finBasis K P
  have h : Submodule.span K (Set.range (c ∘ P.subtype ∘ b)) = P.map c := by
    rw [Set.range_comp, Set.range_comp, ← Submodule.map_span, ← Submodule.map_span,
      b.span_eq, Submodule.map_top, Submodule.range_subtype]
  rw [← h]
  simpa only [Fintype.card_fin] using finrank_range_le_card (R := K) (c ∘ P.subtype ∘ b)

/-- Semilinear conjugation preserves subspace dimensions. -/
theorem finrank_map_eq (c : V →ₛₗ[σ] V) (hc : Function.Involutive c)
    (P : Submodule K V) : finrank K (P.map c) = finrank K P := by
  have h : (P.map c).map c = P := by
    apply le_antisymm
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rwa [hc x]
    · intro x hx
      exact ⟨c x, ⟨x, hx, rfl⟩, hc x⟩
  have h' := finrank_map_le c (P.map c)
  rw [h] at h'
  exact le_antisymm (finrank_map_le c P) h'

/-- The nonnegative paired sum of filtration dimensions in Lemma HLlower. -/
theorem index_nonneg (c : V →ₛₗ[σ] V) (hc : Function.Involutive c)
    (N : ℕ) (F : ℤ → Submodule K V)
    (hop : ∀ i ∈ range N, F ((i : ℤ) + 1) ⊔ (F (-(i : ℤ))).map c = ⊤) :
    0 ≤ (∑ j ∈ Icc (1 - (N : ℤ)) (N : ℤ), (finrank K (F j) : ℝ)) -
      (N : ℝ) * finrank K V := by
  rw [Bands.sum_Icc_eq_sum_range_pairs, sub_nonneg]
  calc
    _ = ∑ _i ∈ range N, (finrank K V : ℝ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      have h := Submodule.finrank_add_le_finrank_add_finrank (F ((i : ℤ) + 1))
        ((F (-(i : ℤ))).map c)
      rw [hop i hi, finrank_top, finrank_map_eq c hc] at h
      exact_mod_cast h

/-! ## Semilinear opposed filtrations -/

/-- A finite filtration opposed by a semilinear involution. The scalar
automorphism is part of the data, so the conjugation map need not be linear
over `K`. -/
structure OpposedFlag where
  scalarMap : K →+* K
  scalarMap_surjective : RingHomSurjective scalarMap
  conjugation : V →ₛₗ[scalarMap] V
  conjugation_involutive : Function.Involutive conjugation
  depth : ℕ
  filtration : ℤ → Submodule K V
  opposed : ∀ i ∈ range depth,
    filtration ((i : ℤ) + 1) ⊔
      (filtration (-(i : ℤ))).map conjugation = ⊤

namespace OpposedFlag

/-- The unpaired filtration index attached to a semilinear opposed flag. -/
noncomputable def index (F : OpposedFlag (K := K) (V := V)) : ℝ :=
  (∑ j ∈ Icc (1 - (F.depth : ℤ)) (F.depth : ℤ),
      (finrank K (F.filtration j) : ℝ)) -
    (F.depth : ℝ) * (finrank K V : ℝ)

/-- The index is nonnegative by pairing the opposed filtration dimensions. -/
theorem index_nonneg (F : OpposedFlag (K := K) (V := V)) : 0 ≤ F.index := by
  letI : RingHomSurjective F.scalarMap := F.scalarMap_surjective
  unfold index
  exact Semilinear.index_nonneg F.conjugation F.conjugation_involutive
    F.depth F.filtration F.opposed

end OpposedFlag

omit [FiniteDimensional K V] [RingHomSurjective σ] in
/-- The quotient by a stable subspace carries the same semilinear involution. -/
theorem involutive_mapQ (c : V →ₛₗ[σ] V) (hc : Function.Involutive c)
    (A : Submodule K V) (hA : A ≤ A.comap c) :
    Function.Involutive (A.mapQ A c hA) := by
  intro x
  refine Quotient.inductionOn x ?_
  intro v
  change A.mkQ (c (c v)) = A.mkQ v
  rw [hc v]

omit [FiniteDimensional K V] in
/-- Opposed subspaces still generate the quotient. -/
theorem image_opposed (c : V →ₛₗ[σ] V) (A : Submodule K V) (hA : A ≤ A.comap c)
    (P Q : Submodule K V) (hop : P ⊔ Q.map c = ⊤) :
    P.map A.mkQ ⊔ (Q.map A.mkQ).map (A.mapQ A c hA) = ⊤ := by
  have h : (Q.map A.mkQ).map (A.mapQ A c hA) = (Q.map c).map A.mkQ := by
    apply le_antisymm
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨c x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨A.mkQ x, ⟨x, hx, rfl⟩, rfl⟩
  rw [h, ← Submodule.map_sup, hop, Submodule.map_top, Submodule.range_mkQ]

/-- The quotient Hodge index is nonnegative under semilinear opposedness. -/
theorem imageIndex_nonneg (c : V →ₛₗ[σ] V) (hc : Function.Involutive c)
    (A : Submodule K V) (hA : A ≤ A.comap c) (N : ℕ) (F : ℤ → Submodule K V)
    (hop : ∀ i ∈ range N, F ((i : ℤ) + 1) ⊔ (F (-(i : ℤ))).map c = ⊤) :
    0 ≤ (∑ j ∈ Icc (1 - (N : ℤ)) (N : ℤ), (finrank K ((F j).map A.mkQ) : ℝ)) -
      (N : ℝ) * finrank K (V ⧸ A) := by
  exact index_nonneg _ (involutive_mapQ c hc A hA) N (fun j => (F j).map A.mkQ)
    (fun i hi => image_opposed c A hA _ _ (hop i hi))

end TateToHodge.Semilinear

