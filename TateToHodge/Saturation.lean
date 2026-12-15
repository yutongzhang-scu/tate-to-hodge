import TateToHodge.DyadicReduction

/-! # Saturating the actual orbit in the dyadic dual lattice

The saturation is the intersection with the fraction-field span.
We use the equivalent integral condition that a nonzero multiple
lies in the lattice. Its quotient is torsion free and hence projective.
-/
noncomputable section
namespace TateToHodge.Saturation
open Module Submodule

variable {R L : Type} [CommRing R] [IsDomain R]
    [AddCommGroup L] [Module R L] (M : Submodule R L)

def sat : Submodule R L where
  carrier := {x | ∃ c : R, c ≠ 0 ∧ c • x ∈ M}
  zero_mem' := ⟨1,one_ne_zero,by simp⟩
  add_mem' := by
    rintro x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
    exact ⟨a*b,mul_ne_zero ha hb,by
      rw [smul_add,mul_smul,mul_smul,smul_comm a b x]
      exact M.add_mem (M.smul_mem b hx) (M.smul_mem a hy)⟩
  smul_mem' := by
    rintro a x ⟨c,hc,hx⟩
    exact ⟨c,hc,by rw [smul_comm]; exact M.smul_mem _ hx⟩

theorem le : M ≤ sat M := fun x hx => ⟨1,one_ne_zero,by simpa⟩

theorem saturated {a : R} (ha : a ≠ 0) (x : L) : a • x ∈ sat M ↔ x ∈ sat M := by
  constructor
  · rintro ⟨c,hc,h⟩
    exact ⟨c*a,mul_ne_zero hc ha,by rw [mul_smul]; exact h⟩
  · exact (sat M).smul_mem a

def inside := M.comap (sat M).subtype

def iso : M ≃ₗ[R] inside M where
  toFun x := ⟨⟨x.val,le M x.property⟩,x.property⟩
  invFun x := ⟨x.val.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section PID
variable [IsPrincipalIdealRing R] [Module.Finite R L]

theorem split : ∃ u : L →ₗ[R] sat M, ∀ x : sat M, u x.val = x := by
  letI : Module.Free R (L ⧸ sat M) := Module.free_iff_noZeroSMulDivisors.mpr (by
    constructor
    intro c x h
    by_cases hz : c = 0
    · exact Or.inl hz
    right
    obtain ⟨x,rfl⟩ := (sat M).mkQ_surjective x
    rw [← map_smul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at h
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((saturated M hz x).mp h))
  obtain ⟨g,hg⟩ := (sat M).mkQ.exists_rightInverse_of_surjective (sat M).range_mkQ
  let u := LinearMap.id - g.comp (sat M).mkQ
  have hu (x : L) : u x ∈ sat M := by
    rw [← Submodule.Quotient.mk_eq_zero,← Submodule.mkQ_apply]
    change (sat M).mkQ (x - g ((sat M).mkQ x)) = 0
    rw [map_sub,sub_eq_zero]
    exact (LinearMap.congr_fun hg _).symm
  refine ⟨u.codRestrict (sat M) hu,fun x => ?_⟩
  apply Subtype.ext
  change x.val - g ((sat M).mkQ x.val) = x.val
  rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero _).mpr x.property,map_zero,sub_zero]

variable [Module.Free R L]

theorem full_rank : finrank R (inside M) = finrank R (sat M) := by
  classical
  let b := Module.finBasis R (sat M)
  obtain ⟨n,a⟩ := (inside M).smithNormalForm b
  have hs : Function.Surjective a.f := by
    intro i
    by_contra hn
    obtain ⟨c,hc,h⟩ := (a.bM i).property
    have hz := a.repr_eq_zero_of_nmem_range (⟨c • a.bM i,h⟩ : inside M) hn
    change a.bM.repr (c • a.bM i) i = 0 at hz
    simp [hc] at hz
  rw [finrank_eq_card_basis a.bN,Fintype.card_fin]
  exact (Fintype.card_fin n).symm.trans
    ((Fintype.card_congr (Equiv.ofBijective a.f ⟨a.f.injective,hs⟩)).trans (Fintype.card_fin _))

theorem rank : finrank R M = finrank R (sat M) :=
  (iso M).finrank_eq.trans (full_rank M)

end PID

variable {H : Type*} [Group H] (ρ : H →* (L ≃ₗ[R] L)) (e : L)

def moduleOf := span R (Set.range (fun g : H => ρ g e))

omit [IsDomain R] in
theorem base : e ∈ moduleOf ρ e := subset_span ⟨1,by change ρ 1 e = e; rw [map_one]; rfl⟩

omit [IsDomain R] in
theorem stable (g : H) (x : L) (hx : x ∈ moduleOf ρ e) :
    ρ g x ∈ moduleOf ρ e := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y,rfl⟩ := hx
    exact subset_span ⟨g*y,by change ρ (g*y) e = ρ g (ρ y e); rw [map_mul]; rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ a b => rw [map_add]; exact add_mem a b
  | smul c x _ a => rw [map_smul]; exact (moduleOf ρ e).smul_mem _ a

theorem stable_sat (g : H) (x : L) (hx : x ∈ sat (moduleOf ρ e)) :
    ρ g x ∈ sat (moduleOf ρ e) := by
  obtain ⟨c,hc,h⟩ := hx
  exact ⟨c,hc,by rw [← map_smul]; exact stable ρ e g _ h⟩

def restrict : H →* (sat (moduleOf ρ e) ≃ₗ[R] sat (moduleOf ρ e)) where
  toFun g := {
    toFun x := ⟨ρ g x.val,stable_sat ρ e g _ x.property⟩
    invFun x := ⟨ρ g⁻¹ x.val,stable_sat ρ e g⁻¹ _ x.property⟩
    left_inv x := Subtype.ext (by change ρ g⁻¹ (ρ g x.val) = x.val; rw [map_inv]; exact (ρ g).symm_apply_apply _)
    right_inv x := Subtype.ext (by change ρ g (ρ g⁻¹ x.val) = x.val; rw [map_inv]; exact (ρ g).apply_symm_apply _)
    map_add' x y := Subtype.ext (map_add (ρ g) x.val y.val)
    map_smul' c x := Subtype.ext (map_smul (ρ g) c x.val) }
  map_one' := by
    apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    change ρ 1 x.val = x.val
    rw [map_one]; rfl
  map_mul' g h := by
    apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    change ρ (g*h) x.val = ρ g (ρ h x.val)
    rw [map_mul]; rfl

end TateToHodge.Saturation
