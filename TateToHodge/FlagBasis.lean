import TateToHodge.Adapted

/-! # Simultaneous bases for a filtration and a subspace

An integer filtration in finite dimension has finitely many distinct
steps. Choose a complement splitting all steps and extend independent
sets separately on the two summands. The subspace need not be a step
of the filtration.
-/
namespace TateToHodge.FlagBasis
open Module Submodule Finset
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def Exhibits (s : Set V) (P : Submodule K V) : Prop :=
  ∃ t ⊆ s, span K t = P

theorem Exhibits.mono {s t : Set V} {P : Submodule K V} (h : Exhibits s P)
    (hst : s ⊆ t) : Exhibits t P := by
  obtain ⟨u,hu,hp⟩ := h
  exact ⟨u,hu.trans hst,hp⟩

theorem Exhibits.map {s : Set V} {P : Submodule K V} (h : Exhibits s P)
    (f : V →ₗ[K] V) : Exhibits (f '' s) (P.map f) := by
  obtain ⟨t,ht,rfl⟩ := h
  exact ⟨_,Set.image_subset f ht,(map_span f t).symm⟩

theorem partial_basis (G : ℤ → Submodule K V) (anti : Antitone G)
    (P : Submodule K V) (J : Finset ℤ) :
    ∃ s : Set V, LinearIndepOn K id s ∧ s ⊆ P ∧
      (∀ i, (∀ j ∈ J, i ≤ j) → s ⊆ G i) ∧
      ∀ j ∈ J, Exhibits s (G j ⊓ P) := by
  induction J using Finset.induction_on_min with
  | h0 => exact ⟨∅,linearIndepOn_empty _ _,Set.empty_subset _,fun _ _ => Set.empty_subset _,by simp⟩
  | step a J ha ih =>
    obtain ⟨s,hs,hp,hg,he⟩ := ih
    let U := G a ⊓ P
    have ht : s ⊆ U := fun _ hx => ⟨hg a (fun j hj => (ha j hj).le) hx,hp hx⟩
    refine ⟨hs.extend ht,hs.linearIndepOn_extend ht,fun _ hx => (hs.extend_subset ht hx).2,
      fun i hi _ hx => anti (hi a (mem_insert_self _ _)) (hs.extend_subset ht hx).1,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact ⟨_,Set.Subset.rfl,(hs.span_extend_eq_span ht).trans (span_eq _)⟩
    · exact (he j hj).mono (hs.subset_extend ht)

theorem restricted (G : ℤ → Submodule K V) (anti : Antitone G)
    (P : Submodule K V) (J : Finset ℤ) :
    ∃ s : Set V, LinearIndepOn K id s ∧ span K s = P ∧
      ∀ j ∈ J, Exhibits s (G j ⊓ P) := by
  obtain ⟨s,hs,hp,_,he⟩ := partial_basis G anti P J
  exact ⟨_,hs.linearIndepOn_extend hp,(hs.span_extend_eq_span hp).trans (span_eq _),
    fun j hj => (he j hj).mono (hs.subset_extend hp)⟩

theorem joint (G : ℤ → Submodule K V) (anti : Antitone G)
    (B : Submodule K V) (J : Finset ℤ) :
    ∃ s : Set V, LinearIndepOn K id s ∧ span K s = ⊤ ∧ Exhibits s B ∧
      ∀ j ∈ J, Exhibits s (G j) := by
  obtain ⟨D,hd,_,hg⟩ := Adapted.finite_steps G anti B J
  obtain ⟨P,hp,_,hdis,ht⟩ := Adapted.extend D B ⊤ hd le_top
  rw [top_inf_eq] at ht
  obtain ⟨s,hs,hsp,hes⟩ := restricted G anti P J
  obtain ⟨t,ht',htb,het⟩ := restricted G anti B J
  refine ⟨s ∪ t,hs.union ht' (by simpa [hsp,htb] using hdis),
    by rw [span_union,hsp,htb,top_unique ht],⟨t,Set.subset_union_right,htb⟩,?_⟩
  intro j hj
  obtain ⟨u,hu,he⟩ := hes j hj
  obtain ⟨v,hv,hf⟩ := het j hj
  refine ⟨u ∪ v,Set.union_subset_union hu hv,?_⟩
  have hle : G j ≤ G j ⊓ P ⊔ B :=
    (hg j hj).trans (sup_le_sup_right (inf_le_inf_left _ hp) _)
  rw [span_union,he,hf,inf_comm (G j) B,← sup_inf_assoc_of_le B inf_le_left,
    inf_eq_right.mpr hle]

theorem representatives [FiniteDimensional K V] (G : ℤ → Submodule K V) (anti : Antitone G) :
    ∃ J : Finset ℤ, ∀ i, ∃ j ∈ J, G i = G j := by
  let d := finrank K V
  have pick (k : Fin (d+1)) : ∃ j, ∀ i, finrank K (G i) = k.val → G i = G j := by
    by_cases h : ∃ i, finrank K (G i) = k.val
    · obtain ⟨j,hj⟩ := h
      refine ⟨j,fun i hi => ?_⟩
      rcases le_total i j with hle|hle
      · exact (eq_of_le_of_finrank_eq (anti hle) (hj.trans hi.symm)).symm
      · exact eq_of_le_of_finrank_eq (anti hle) (hi.trans hj.symm)
    · exact ⟨0,fun i hi => (h ⟨i,hi⟩).elim⟩
  choose a ha using pick
  refine ⟨univ.image a,fun i => ?_⟩
  let k : Fin (d+1) := ⟨finrank K (G i),Nat.lt_succ_of_le (G i).finrank_le⟩
  exact ⟨a k,mem_image.mpr ⟨k,mem_univ _,rfl⟩,ha k i rfl⟩

theorem simultaneous [FiniteDimensional K V] (G : ℤ → Submodule K V) (anti : Antitone G)
    (B : Submodule K V) :
    ∃ (s : Set V) (b : Basis s K V), Exhibits (Set.range b) B ∧
      ∀ j, Exhibits (Set.range b) (G j) := by
  obtain ⟨J,hJ⟩ := representatives G anti
  obtain ⟨s,hs,hsp,hb,he⟩ := joint G anti B J
  have heq : Set.range (fun x : s => id (x : V)) = s := by
    ext x
    exact ⟨by rintro ⟨y,rfl⟩; exact y.property,fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
  let b := Basis.mk hs.linearIndependent (by rw [heq,hsp])
  have hr : Set.range b = s := by rw [show ⇑b = _ from Basis.coe_mk _ _,heq]
  refine ⟨s,b,hr.symm ▸ hb,fun i => ?_⟩
  obtain ⟨j,hj,hi⟩ := hJ i
  rw [hi,hr]
  exact he _ hj

end TateToHodge.FlagBasis
