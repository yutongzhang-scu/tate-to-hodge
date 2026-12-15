import TateToHodge.SpreadCoordinates

/-! # A single arithmetic image for both comparisons

The arithmetic group comes from a homomorphism out of the fundamental
group of each component. Orbit height and packet return are separate.
The return theorem below sees the basis marking of the *entire* lattice.
In particular it does not depend on a quotient by a rational subspace.
-/
noncomputable section
namespace TateToHodge.Mon
open Augment MatrixPeriods PeriodField GenericFrame Module WireComparison Filter Topology
open Marking WireRows

variable {r : ℕ} {G U Y : Type} [Group G] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup Y] [Module ℚ_[2] Y] [MulAction G Y]
    {b : Basis (Fin r) ℂ U} {d : Etale r G Y} {e : Dual ℂ U} {v : Y}

/-- The common sequence of geometric components and the one fixed
spreading precede every finite-depth choice. -/
structure Sequence (G : Type) [Group G] where
  π : ℕ → Type
  [group : ∀ k, Group (π k)]
  hom : ∀ k, π k →* G
  K : ℕ → ℝ
  grows : Tendsto K atTop atTop
  integers : ∀ k, ∃ u : ℕ, K k = u
  above : ∀ k, 1 ≤ K k
  err : ℕ → ℝ
  fast : FineSheet.Fast K err
  α₀ : ℝ
  pos : 0 < α₀
  lt : α₀ < 1

attribute [instance] Sequence.group

namespace Sequence
variable (s : Sequence G)

def H (k : ℕ) := (s.hom k).range

/-- Coordinates in the full augmented dual lattice. -/
def dualBasis (r : ℕ) := (zn r).reindex (finCongr (dimension r)).symm

def representation (d : Etale r G Y) (k m : ℕ) :=
  DyadicReduction.representation (dualBasis r) (d.onProd.comp (s.H k).subtype) m

def basisImage (d : Etale r G Y) (k m : ℕ) (g : s.H k) :
    Fin (finrank ℂ (W r)) → Wire (finrank ℂ (W r)) m :=
  fun i => s.representation d k m g ((Pi.basisFun (ZMod (2^m)) _) i)

abbrev Fiber (d : Etale r G Y) (k m : ℕ) := Set.range (s.basisImage d k m)

instance fiberFinite (d : Etale r G Y) (k m : ℕ) : Fintype (s.Fiber d k m) :=
  Fintype.ofFinite _

/-- The component group acts transitively on the orbit, so the
marking cover is connected. -/
theorem transitive (d : Etale r G Y) (k m : ℕ) (x y : s.Fiber d k m) :
    ∃ g : s.π k, ∀ i, s.representation d k m ((s.hom k).rangeRestrict g) (x.val i) =
      y.val i := by
  obtain ⟨_,⟨g,rfl⟩⟩ := x
  obtain ⟨_,⟨h,rfl⟩⟩ := y
  obtain ⟨t,ht⟩ := (h * g⁻¹).property
  refine ⟨t,fun i => ?_⟩
  have he : (s.hom k).rangeRestrict t = h*g⁻¹ := Subtype.ext ht
  rw [he]
  change s.representation d k m (h*g⁻¹)
    ((s.representation d k m g) _) = (s.representation d k m h) _
  rw [← LinearEquiv.mul_apply,← map_mul,inv_mul_cancel_right]

structure Return (a : Marking.Base) (d : Etale r G Y) (k m : ℕ) where
  point : ClosedPoint a (s.Fiber d k m) (s.K k) s.α₀ (s.err k)
  transport : NumberPackets.Emb point.F → s.π k
  places : ∀ c σ, σ ∈ point.packet c →
    s.basisImage d k m ((s.hom k).rangeRestrict (transport σ)) = c.val

/-- (A1), return on the connected marking cover, prior to choosing
any row, subband or packet label. -/
structure Returns (a : Marking.Base) (d : Etale r G Y) where
  start : ℝ → ℕ
  points : ∀ ε : ℝ, 0 < ε → ∀ k, start ε ≤ k →
    let m := depth ε (s.K k)
    (∀ x y : s.Fiber d k m, ∃ g : s.π k, ∀ i,
      s.representation d k m ((s.hom k).rangeRestrict g) (x.val i) = y.val i) →
    s.Return a d k m

/-- (A2), Theorem 6.1 at a fixed integral vector. This theorem concerns
the rational orbit *span* and the saturated index only. -/
def Estimate (d : Etale r G Y) (h : Hodge b) (x : Z r × ℤ_[2]) : Prop :=
  ∀ A : ℕ → ℕ,
    (∀ k j, ∃ z : ℤ, |z| ≤ (A k : ℤ) ∧ (dualBasis r).coord j x = (z:ℤ_[2])) →
    Dyadic.Subpower s.K A →
    (∀ j, Twist h.Fplus h.depth j ≠ Twist h.Fplus h.depth (j+1) →
      0 ≤ j ∧ j ≤ 2*(h.depth:ℤ)) →
    let l : ∀ k, Integral (s.H k) (finrank ℂ (W r)) := fun k =>
      { L := Z r × ℤ_[2]
        marking := dualBasis r
        rho := d.onProd.comp (s.H k).subtype
        e := x }
    ∃ D : ℕ → Submodule ℚ (RationalOrbit.Row (finrank ℂ (W r)) ℚ),
      (∀ k, RationalOrbit.over ℚ_[2] (D k) = (l k).space) ∧
      RationalOrbit.Small s.K D ∧ Dyadic.Subpower s.K (fun k => (l k).index)

variable {s} {a : Marking.Base} (u : Row b d e v) (h : Hodge b)
    (estimate : s.Estimate d h (u.z,1)) (control : Variation a r h.depth)
    (band : ℕ → ℕ → ℝ)

def data (s : Sequence G) (u : Row b d e v) (h : Hodge b)
    (estimate : s.Estimate d h (u.z,1)) (control : Variation a r h.depth)
    (band : ℕ → ℕ → ℝ) : ArithmeticOrbit.Data ℚ_[2] s.H v where
  W := W r
  flag := h.flag
  cont := h.continuous
  decreasing := h.range.1
  low := h.range.2.1
  high := h.range.2.2
  e := Row.eval b e
  basis := Row.bettiBasis r
  realBasis j := by rw [Row.bettiBasis,Basis.reindex_apply]; exact h.basis_real _
  lattice k := u.lattice (s.H k)
  mark := d.mark2.toEquiv.toEmbedding
  last := d.last
  normalized := d.normalized
  etale k := u.compatible (s.H k)
  K := s.K
  grows := s.grows
  integral := s.integers
  above := s.above
  integralRow j := by
    obtain ⟨k,hk,he⟩ := u.integral j
    exact ⟨k,hk,fun i => he _⟩
  orbitEstimate A hA hsub htw := by
    refine estimate A ?_ hsub htw
    intro k j
    obtain ⟨m,hm,he⟩ := hA k j
    obtain ⟨z,hz,hz'⟩ := u.integral j
    have eq : m = z := by exact_mod_cast he.symm.trans hz
    subst z
    exact ⟨m,hm,hz' (s.H k)⟩
  α₀ := s.α₀
  pos := s.pos
  lt := s.lt
  threshold := band
  base := a
  chart := control.control
  err := s.err
  fast := s.fast

def returnData (ret : s.Returns a d) :
    (s.data u h estimate control band).A1 where
  threshold := ret.start
  atScale ε hε k hk q hq := by
    let m := depth ε (s.K k)
    let z := ret.points ε hε k hk (s.transitive d k m)
    exact {
      closed := z.point
      lift σ := (s.hom k).rangeRestrict (z.transport σ)
      marked c σ hc := Subtype.ext (z.places c σ hc) }

end Sequence
end TateToHodge.Mon
