import TateToHodge.UnitFlag

/-! # Integral comparison for the augmented row

The dual marking uses the transpose basis. Its comparison with the
dyadic lattice is required only for the original unaugmented system.
All last-coordinate identities are proved here.
-/
noncomputable section
namespace TateToHodge.Augment
open Module WireComparison

variable {r : ℕ} {G Y U : Type} [Group G] [AddCommGroup Y] [Module ℚ_[2] Y]
    [MulAction G Y] [AddCommGroup U] [Module ℂ U]

abbrev Z (r : ℕ) := Fin r → ℤ_[2]
abbrev Q (r : ℕ) := Fin r → ℚ_[2]
def cast (l : Z r) : Q r := fun i => algebraMap ℤ_[2] ℚ_[2] (l i)

/-- Lattice marking of an arithmetic local system before the unit is
added. No orbit span or exponent is assumed. -/
structure Etale (r : ℕ) (G Y : Type) [Group G] [AddCommGroup Y] [Module ℚ_[2] Y]
    [MulAction G Y] where
  basis : Y ≃ₗ[ℚ_[2]] Q r
  rho : G →* (Z r ≃ₗ[ℤ_[2]] Z r)
  integral : ∀ g y, basis (g • basis.symm (cast y)) = cast (rho g y)

/-- The Betti and étale rows come from the same integral element. -/
structure Row (b : Basis (Fin r) ℂ U) (d : Etale r G Y) (e : U →ₗ[ℂ] ℂ) (v : Y) where
  c : Fin r → ℤ
  betti : ∀ j, e (b j) = c j
  etale : ∀ j, d.basis v j = (c j : ℚ_[2])

def zn (r : ℕ) := enlarged (Pi.basisFun ℤ_[2] (Fin r))
def qn (r : ℕ) := enlarged (Pi.basisFun ℚ_[2] (Fin r))

namespace Etale
variable (d : Etale r G Y)

abbrev Full (r : ℕ) := (Z r × ℤ_[2])

def onProd : G →* (Full r ≃ₗ[ℤ_[2]] Full r) where
  toFun g := (d.rho g).prodCongr (LinearEquiv.refl _ _)
  map_one' := by ext x <;> simp
  map_mul' a b := by ext x <;> simp

def coordinates : (Y × ℚ_[2]) ≃ₗ[ℚ_[2]] Q (r+1) :=
  (d.basis.prodCongr (LinearEquiv.refl _ _)).trans (qn r).equivFun

def mark2 : (Y × ℚ_[2]) ≃ₗ[ℚ_[2]] Q (finrank ℂ (W r)) :=
  d.coordinates.trans
    (LinearEquiv.piCongrLeft ℚ_[2] (fun _ => ℚ_[2]) (finCongr (dimension r)).symm)

def last : Dual ℚ_[2] (Q (finrank ℂ (W r))) :=
  (LinearMap.snd ℚ_[2] Y ℚ_[2]).comp d.mark2.symm.toLinearMap

theorem normalized (v : Y) : d.last (d.mark2 (v,1)) = 1 := by simp [last]

theorem mark2_apply (v : Y) (c : ℚ_[2]) (i : Fin (finrank ℂ (W r))) :
    d.mark2 (v,c) i = (qn r).repr (d.basis v,c) (finCongr (dimension r) i) := rfl
end Etale

variable {b : Basis (Fin r) ℂ U} {d : Etale r G Y} {e : U →ₗ[ℂ] ℂ} {v : Y}

namespace Row
variable (a : Row b d e v)

def z : Z r := fun i => a.c i

theorem match_etale : d.basis v = cast a.z := by
  funext i
  simp only [a.etale,cast,z,map_intCast]

theorem translate (g : G) : d.basis (g • v) = cast (d.rho g a.z) := by
  rw [← d.integral,← a.match_etale,LinearEquiv.symm_apply_apply]

def lattice (H : Subgroup G) : Integral H (finrank ℂ (W r)) where
  L := Z r × ℤ_[2]
  marking := (zn r).reindex (finCongr (dimension r)).symm
  rho := d.onProd.comp H.subtype
  e := (a.z,1)

theorem compatible (H : Subgroup G) (g : H) :
    (a.lattice H).vector g = d.mark2 ((g:G) • v,1) := by
  funext i
  rw [Etale.mark2_apply,a.translate]
  change algebraMap ℤ_[2] ℚ_[2]
    (((zn r).reindex (finCongr (dimension r)).symm).repr (d.rho g a.z,1) i) = _
  rw [Basis.repr_reindex_apply]
  change algebraMap ℤ_[2] ℚ_[2] ((zn r).repr _ (finCongr (dimension r) i)) = _
  obtain ⟨j,hj⟩ := finSumFinEquiv.surjective (finCongr (dimension r) i)
  rw [← hj]
  cases j <;> simp [zn,qn,enlarged,cast,Basis.repr_reindex_apply]

def eval (b : Basis (Fin r) ℂ U) (e : U →ₗ[ℂ] ℂ) : W r →ₗ[ℂ] ℂ :=
  (Graph.normalizedRow e).comp (mark b).toLinearMap

def bettiBasis (r : ℕ) := (bW r).reindex (finCongr (dimension r)).symm

theorem integral (i : Fin (finrank ℂ (W r))) :
    ∃ k : ℤ, eval b e (bettiBasis r i) = (k:ℂ) ∧
      ∀ H : Subgroup G, (a.lattice H).marking.coord i (a.lattice H).e = (k:ℤ_[2]) := by
  rw [bettiBasis,Basis.reindex_apply,eval,LinearMap.comp_apply,LinearEquiv.coe_coe,to_basis]
  change ∃ k : ℤ, Graph.normalizedRow e (enlarged b (finCongr (dimension r) i)) = _ ∧ _
  obtain ⟨j,hj⟩ := finSumFinEquiv.surjective (finCongr (dimension r) i)
  have rep (H : Subgroup G) : (a.lattice H).marking.coord i (a.lattice H).e =
      (zn r).repr (a.z,1) (finSumFinEquiv j) := by
    rw [hj]
    change ((zn r).reindex (finCongr (dimension r)).symm).repr (a.z,1) i = _
    rw [Basis.repr_reindex_apply]; rfl
  rw [← hj]
  cases j with
  | inl j =>
    refine ⟨a.c j,?_,?_⟩
    · rw [inl]; simp [Graph.normalizedRow,a.betti]
    · intro H
      rw [rep]
      simp [zn,enlarged,Basis.repr_reindex_apply,z]
  | inr j =>
    refine ⟨1,?_,?_⟩
    · rw [inr]; simp [Graph.normalizedRow]
    · intro H
      rw [rep]
      simp [zn,enlarged,Basis.repr_reindex_apply]

end Row
end TateToHodge.Augment
