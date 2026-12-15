import TateToHodge.RationalOrbit
import TateToHodge.FiniteMarkings

/-! # Computing the dyadic orbit in the marked dual

A translate is evaluated in the integral coordinates, then embedded
in the fraction field. The span there determines its saturation and
its rank over the valuation ring.
-/
noncomputable section
namespace TateToHodge.WireComparison
open Module Submodule Saturation RationalOrbit

structure Integral {G : Type*} [Group G] (H : Subgroup G) (r : ℕ) where
  L : Type
  [add : AddCommGroup L]
  [mod : Module ℤ_[2] L]
  [free : Module.Free ℤ_[2] L]
  [finite : Module.Finite ℤ_[2] L]
  marking : Basis (Fin r) ℤ_[2] L
  rho : H →* (L ≃ₗ[ℤ_[2]] L)
  e : L

attribute [instance] Integral.add Integral.mod Integral.free Integral.finite

namespace Integral
variable {G : Type*} [Group G] {H : Subgroup G} {r : ℕ} (d : Integral H r)

abbrev M := moduleOf d.rho d.e

def index := Nat.card (↥(sat d.M) ⧸ inside d.M)

def coord : d.L →ₗ[ℤ_[2]] Row r ℚ_[2] where
  toFun x i := algebraMap ℤ_[2] ℚ_[2] (d.marking.coord i x)
  map_add' x y := by ext i; simp
  map_smul' a x := by
    ext i
    simp only [Pi.smul_apply,map_smul,smul_eq_mul,map_mul,RingHom.id_apply,Algebra.smul_def]

theorem injective : Function.Injective d.coord := by
  intro x y h
  apply d.marking.equivFun.injective
  funext i
  exact IsFractionRing.injective ℤ_[2] ℚ_[2] (congrFun h i)

def vector (g : H) := d.coord (d.rho g d.e)
def space := span ℚ_[2] (Set.range d.vector)

theorem mem (x : d.L) (hx : x ∈ d.M) : d.coord x ∈ d.space := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,rfl⟩ := hx
    exact subset_span (Set.mem_range_self g)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ a b => rw [map_add]; exact add_mem a b
  | smul c x _ a => rw [map_smul]; exact d.space.smul_of_tower_mem c a

theorem rank : finrank ℤ_[2] d.M = finrank ℚ_[2] d.space := by
  let b := Module.finBasis ℤ_[2] d.M
  let f := d.coord.comp d.M.subtype
  let u := f ∘ b
  have hi : LinearIndependent ℚ_[2] u :=
    (LinearIndependent.iff_fractionRing ℤ_[2] ℚ_[2]).mp
      (b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr
        (d.injective.comp d.M.subtype_injective)))
  have hs : d.space = span ℚ_[2] (Set.range u) := by
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨g,rfl⟩
      let y : d.M := ⟨d.rho g d.e,subset_span ⟨g,rfl⟩⟩
      have he : d.vector g = ∑ i, b.repr y i • u i := by
        simpa only [map_sum,map_smul] using (congrArg f (b.sum_repr y)).symm
      rw [he]
      exact Submodule.sum_mem _ fun i _ =>
        (span ℚ_[2] (Set.range u)).smul_of_tower_mem _ (subset_span (Set.mem_range_self i))
    · apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact d.mem _ (b i).property
  rw [hs,finrank_span_eq_card hi,Fintype.card_fin]

theorem sat_iff (x : d.L) : x ∈ sat d.M ↔ d.coord x ∈ d.space := by
  constructor
  · rintro ⟨c,hc,h⟩
    have hn : algebraMap ℤ_[2] ℚ_[2] c ≠ 0 := by
      rw [← map_zero (algebraMap ℤ_[2] ℚ_[2])]
      exact (IsFractionRing.injective ℤ_[2] ℚ_[2]).ne hc
    have he := d.mem _ h
    rw [map_smul,← IsScalarTower.algebraMap_smul ℚ_[2] c (d.coord x)] at he
    exact (d.space.smul_mem_iff hn).mp he
  · intro h
    have he : ∃ c : ℤ_[2], c ≠ 0 ∧ ∃ z ∈ d.M, c • d.coord x = d.coord z := by
      generalize d.coord x = w at h ⊢
      induction h using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨g,rfl⟩ := hy
        exact ⟨1,one_ne_zero,_,subset_span ⟨g,rfl⟩,one_smul _ _⟩
      | zero => exact ⟨1,one_ne_zero,0,d.M.zero_mem,by simp⟩
      | add y z _ _ a b =>
        obtain ⟨c,hc,u,hu,he⟩ := a
        obtain ⟨t,ht,v,hv,hf⟩ := b
        exact ⟨c*t,mul_ne_zero hc ht,_,d.M.add_mem (d.M.smul_mem t hu) (d.M.smul_mem c hv),
          by rw [smul_add,mul_smul,mul_smul,smul_comm c t y,he,hf,map_add,map_smul,map_smul]⟩
      | smul a y _ hy =>
        obtain ⟨c,hc,u,hu,he⟩ := hy
        obtain ⟨s,t,ht,rfl⟩ := IsFractionRing.div_surjective (A := ℤ_[2]) a
        have htn := nonZeroDivisors.ne_zero ht
        have hn : algebraMap ℤ_[2] ℚ_[2] t ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective ℤ_[2] ℚ_[2])).mpr htn
        refine ⟨t*c,mul_ne_zero htn hc,_,d.M.smul_mem s hu,?_⟩
        rw [mul_smul,smul_comm c,he,map_smul,
          ← IsScalarTower.algebraMap_smul ℚ_[2] t,smul_smul,mul_div_cancel₀ _ hn,
          IsScalarTower.algebraMap_smul]
    obtain ⟨c,hc,z,hz,he⟩ := he
    exact ⟨c,hc,(d.injective ((map_smul d.coord c x).trans he)).symm ▸ hz⟩

end Integral
end TateToHodge.WireComparison
