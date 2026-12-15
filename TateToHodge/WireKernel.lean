import TateToHodge.IntegralKernel
import TateToHodge.QuotientRows

/-! # Identification of the wire quotient at every depth

The kernel of restriction to the saturated dual is exactly the
reduction of the integral points of the same rational annihilator
used for the Hodge-grid residue. No compatibility with the Hodge
filtration is needed.
-/
noncomputable section
namespace TateToHodge.WireComparison
open Module Submodule WireRows DyadicReduction RationalOrbit IntegralKernel
variable {G : Type*} [Group G] {H : Subgroup G} {r q m : ℕ}
  {W : Type} [AddCommGroup W] [Module ℂ W]

namespace Integral
variable (d : Integral H r) (D : Submodule ℚ (Row r ℚ))
  (hd : over ℚ_[2] D = d.space) (h : finrank ℚ_[2] d.space = q)

def fromZ (z : Z r) := d.marking.equivFun.symm (fun i => (z i : ℤ_[2]))

theorem integrals (z : Z r) : d.coord (d.fromZ z) = extend ℚ_[2] (integers z) := by
  funext i
  change algebraMap ℤ_[2] ℚ_[2] (d.marking.equivFun (d.fromZ z) i) =
    algebraMap ℚ ℚ_[2] (z i : ℚ)
  rw [fromZ,LinearEquiv.apply_symm_apply,map_intCast,map_intCast]

theorem on_wire (x : Wire r m) (l : d.L) :
    chart d.marking m x l = ∑ i, x i * PadicInt.toZModPow m (d.marking.coord i l) := by
  have he := congrArg (chart d.marking m x) (d.marking.sum_repr l)
  rw [← he,map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul,scalar,chart_basis,mul_comm]
    rfl

theorem on_integers (x : Wire r m) (z : Z r) :
    chart d.marking m x (d.fromZ z) = ∑ i, x i * (z i : ZMod (2^m)) := by
  rw [d.on_wire]
  apply Finset.sum_congr rfl
  intro i _
  change _ * PadicInt.toZModPow m (d.marking.equivFun (d.fromZ z) i) = _
  rw [fromZ,LinearEquiv.apply_symm_apply,map_intCast]

theorem annihilator (x : Wire r m) :
    (d.level h m).project m le_rfl x = 0 ↔
      ∀ l ∈ Saturation.sat d.M, chart d.marking m x l = 0 := by
  have he (l : Saturation.sat d.M) :
      chart (d.basis h) m ((d.level h m).project m le_rfl x) l =
      chart d.marking m x l.val :=
    (evaluate d.marking d.M (d.basis h) le_rfl x l).trans (same_level m _)
  constructor
  · intro hx l hl
    rw [← he ⟨l,hl⟩,hx,map_zero]; rfl
  · intro hv
    apply (chart (d.basis h) m).injective
    apply LinearMap.ext
    intro l
    rw [he,hv l.val l.property,map_zero]; rfl

theorem integral_form {w : Z r} {l : d.L}
    (hv : form ℚ_[2] w (d.coord l) = 0) :
    chart d.marking m (IntegralKernel.reduce m w) l = 0 := by
  let x := ∑ i, (w i : ℤ_[2]) * d.marking.coord i l
  have hx : x = 0 := by
    apply IsFractionRing.injective ℤ_[2] ℚ_[2]
    rw [map_zero]
    unfold x
    simp only [map_sum,map_mul,map_intCast]
    exact hv
  have he := congrArg (PadicInt.toZModPow m) hx
  unfold x at he
  simp only [map_zero,map_sum,map_mul,map_intCast] at he
  rw [d.on_wire]
  exact he

include hd in
theorem quotient_kernel (b : Basis (Fin r) ℂ W) (x : Wire r m) :
    (d.level h m).project m le_rfl x = 0 ↔
      ∃ w : Z r, IntegralKernel.vector b w ∈ (betti D b).dualCoannihilator ∧
        IntegralKernel.reduce m w = x := by
  rw [d.annihilator h]
  constructor
  · intro hx
    apply IntegralKernel.lift D b x
    intro z hz
    rw [← d.on_integers]
    apply hx
    rw [d.sat_iff,d.integrals,← hd]
    exact (reflect D ℚ_[2] _).mpr hz
  · rintro ⟨w,hw,rfl⟩ l hl
    have hD := (orthogonal D ℚ_[2] w).mpr ((betti_test D b w).mp hw)
    rw [hd] at hD
    exact d.integral_form (hD ((d.sat_iff l).mp hl))

end Integral

/-- The quotient instruction must agree with the integral kernel and be
surjective for all depths, before any subbands are cut. -/
def Realizes {H : ℕ → Subgroup G} {n : ℕ} (p : Plan H q n) (u : p.QuotientMaps r)
    (b : Basis (Fin r) ℂ W) (E : ℕ → Submodule ℂ W) : Prop :=
  ∀ k m, Function.Surjective ((u.level k m).project m le_rfl) ∧
    ∀ x, (u.level k m).project m le_rfl x = 0 ↔
    ∃ w : Z r, IntegralKernel.vector b w ∈ E k ∧ IntegralKernel.reduce m w = x

theorem realizes {H : ℕ → Subgroup G} {n : ℕ} {p : Plan H q n}
    (a : ∀ s, Integral (H s) r)
    (h : ∀ s, ∃ hq : finrank ℚ_[2] (a s).space = q, ∀ j, p.action s j = (a s).reduce hq j)
    (b : Basis (Fin r) ℂ W) (D : ℕ → Submodule ℚ (Row r ℚ))
    (hd : ∀ s, over ℚ_[2] (D s) = (a s).space) :
    Realizes p (Plan.QuotientMaps.fromIntegral a h) b (fun s => (betti (D s) b).dualCoannihilator) := by
  intro k m
  exact ⟨(Plan.QuotientMaps.fromIntegral (p := p) a h).level k m |>.onto _ _,
    (a k).quotient_kernel (D k) (hd k) (h k).choose b⟩

end TateToHodge.WireComparison
