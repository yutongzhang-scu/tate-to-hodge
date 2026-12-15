import TateToHodge.NumberPackets
import TateToHodge.MarkedReturn

/-! # The finite cover of basis markings
The fiber of the connected cover is the orbit of the standard basis. The
action on any quotient of depth at most the marking depth factors through
this orbit. This is the finite-set side of SGA 1, V §7. The arithmetic
return on that cover is [Mon, Lemma 4.2].
-/
noncomputable section
namespace TateToHodge.Marking
open NumberPackets WireRows Module

/-- Fixed number field and affine coordinates of the common spreading. -/
structure Base where
  E : IntermediateField ℚ ℂ
  [finite : FiniteDimensional ℚ E]
  containsI : Complex.I ∈ E
  n : ℕ
  locus : Set (Fin n → ℂ)
  x : Fin n → ℂ
  onBase : x ∈ locus

attribute [instance] Base.finite

variable {H : Type*} [Group H] {r q m : ℕ} {A : ∀ j, Action H q j}

/-- A quotient of the marked lattice, reduced at every smaller depth. -/
structure Level (A : ∀ j, Action H q j) (r m : ℕ) where
  rep : H →* (Wire r m ≃ₗ[ZMod (2^m)] Wire r m)
  project : ∀ j, j ≤ m → Wire r m →+ Wire q j
  onto : ∀ j hj, Function.Surjective (project j hj)
  equivariant : ∀ j hj g v, project j hj (rep g v) = (A j).rho g (project j hj v)

namespace Level
variable (l : Level A r m)

def basisImage (g : H) : Fin r → Wire r m :=
  fun i => l.rep g ((Pi.basisFun (ZMod (2^m)) (Fin r)) i)

abbrev Orbit := Set.range l.basisImage

instance orbitFinite : Fintype l.Orbit := Fintype.ofFinite _

def label : H → l.Orbit := Set.rangeFactorization l.basisImage

theorem surjective : Function.Surjective l.label := by
  rintro ⟨_,g,rfl⟩
  exact ⟨g,rfl⟩

theorem rep_eq {g h : H} (he : l.label g = l.label h) : l.rep g = l.rep h := by
  apply LinearEquiv.toLinearMap_injective
  apply (Pi.basisFun (ZMod (2^m)) (Fin r)).ext
  exact fun i => congrFun (congrArg Subtype.val he) i

theorem rho_eq {g h : H} (he : l.label g = l.label h) {j : ℕ} (hj : j ≤ m) :
    (A j).rho g = (A j).rho h := by
  apply Equiv.ext
  intro x
  obtain ⟨v,rfl⟩ := l.onto j hj x
  rw [← l.equivariant,← l.equivariant,l.rep_eq he]

theorem ratio {g h : H} (hh : l.label h = l.label 1) :
    l.label (g * h⁻¹) = l.label g := by
  apply Subtype.ext
  change l.basisImage (g * h⁻¹) = l.basisImage g
  unfold basisImage
  rw [map_mul,map_inv,l.rep_eq hh,map_one,inv_one,mul_one]

def descend (j : ℕ) (_hj : j ≤ m) (c : l.Orbit) : Equiv.Perm (Wire q j) :=
  (A j).rho (Function.surjInv l.surjective c)

theorem descend_label (j : ℕ) (hj : j ≤ m) (g : H) :
    l.descend j hj (l.label g) = (A j).rho g :=
  l.rho_eq (Function.surjInv_eq _ _) hj

theorem degree : Fintype.card l.Orbit ≤ 2^(m*r^2) :=
  Dyadic.cover r m (fun c : l.Orbit => c.val) Subtype.val_injective

end Level

variable {b : Base} {K ε α₀ err : ℝ}

/-- The part of [Mon, Lemma 4.2] concerning a finite set of sheets. The
tuple on the fixed spreading is evaluated at embeddings of a single field.
Here `F` may already include all finite data of the prescribed measurements. -/
structure ClosedPoint (b : Base) (S : Type) [Fintype S] (K α₀ err : ℝ) where
  F : Type
  [field : Field F]
  [rat : Algebra ℚ F]
  [finite : FiniteDimensional ℚ F]
  base : b.E →ₐ[ℚ] F
  z : Fin b.n → F
  packet : S → Finset (Emb F)
  over : ∀ c σ, σ ∈ packet c → ∀ a, σ (base a) = (a : ℂ)
  inBase : ∀ c σ, σ ∈ packet c → (fun i => σ (z i)) ∈ b.locus
  near : ∀ c σ, σ ∈ packet c → dist (fun i => σ (z i)) b.x ≤ err
  δ : ℝ
  pos : 0 < δ
  lower : ∀ c, δ ≤ mass (packet c)
  bound : (1 + height z + Real.log K) / δ ≤ (Fintype.card S : ℝ) * K^α₀

attribute [instance] ClosedPoint.field ClosedPoint.rat ClosedPoint.finite

/-- Étale transport of the marking from a common geometric fiber. For
embeddings off the packets the lift can be filled in arbitrarily. The
identity of labels, and hence the action at every smaller depth, is
required for every embedding in each prescribed packet. -/
structure Placed (b : Base) (l : Level A r m) (K α₀ err : ℝ) where
  closed : ClosedPoint b l.Orbit K α₀ err
  lift : Emb closed.F → H
  marked : ∀ c σ, σ ∈ closed.packet c → l.label (lift σ) = c

namespace Placed
variable {l : Level A r m} (u : Placed b l K α₀ err)

def between (σ τ : Emb u.closed.F) : H := u.lift τ * (u.lift σ)⁻¹

theorem label_between {σ τ : Emb u.closed.F} {c : l.Orbit}
    (hσ : σ ∈ u.closed.packet (l.label 1)) (hτ : τ ∈ u.closed.packet c) :
    l.label (u.between σ τ) = c :=
  (l.ratio (u.marked _ σ hσ)).trans (u.marked _ τ hτ)

theorem unique {σ : Emb u.closed.F} {c c' : l.Orbit}
    (hc : σ ∈ u.closed.packet c) (hc' : σ ∈ u.closed.packet c') : c = c' :=
  (u.marked c σ hc).symm.trans (u.marked c' σ hc')

theorem compose (σ τ υ : Emb u.closed.F) : u.between τ υ * u.between σ τ = u.between σ υ := by
  simp [between,mul_assoc]

end Placed

namespace ClosedPoint
variable {l : Level A r (depth ε K)} (u : ClosedPoint b l.Orbit K α₀ err)

def point : Return K ε α₀ r where
  Cover := l.Orbit
  lifts := Subtype.val
  faithful := Subtype.val_injective
  degree := finrank ℚ u.F
  packet c := (u.packet c).map (number u.F).toEmbedding
  distance i := dist (fun j => (number u.F).symm i (u.z j)) b.x
  nonneg _ := dist_nonneg
  height := height u.z
  δ := u.δ
  mass c := by rw [Finset.card_map]; exact u.lower c
  positive := u.pos
  bound := u.bound

def fiber : Fiber A u.point err where
  label := l.label
  onto := l.surjective
  near c _ hs := u.near c _ (Finset.mem_map_equiv.mp hs)
  reduce := l.descend
  commutes := l.descend_label

def marked : Marked A K ε α₀ r err := ⟨u.point,u.fiber⟩

theorem populated (c : l.Orbit) : (u.packet c).Nonempty :=
  mass_pos.mp (u.pos.trans_le (u.lower c))

end ClosedPoint
end TateToHodge.Marking
