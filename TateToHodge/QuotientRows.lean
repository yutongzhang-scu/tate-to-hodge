import TateToHodge.WireComparison

/-! # The quotient and the marked row on the full band

Restriction to the saturated orbit lattice commutes with evaluation.
This proves the factorization required for pushforward on the entire
band as well as on every shorter band, before any grid is chosen.
-/
noncomputable section
namespace TateToHodge.WireComparison
open DyadicReduction WireRows Module

variable {G : Type*} [Group G] {q n r : ℕ}

theorem same_level (m : ℕ) (x : ZMod (2^m)) : lower (le_refl m) x = x := by
  have h := ZMod.natCast_zmod_val x
  conv => lhs; rw [← h]
  change ZMod.castHom (pow_dvd_pow 2 (le_refl m)) (ZMod (2^m)) (x.val : ZMod (2^m)) = x
  rw [map_natCast,h]

namespace Integral
variable {H : Subgroup G} (d : Integral H r) (h : finrank ℚ_[2] d.space = q)

def ambient (m : ℕ) := action d.marking d.rho d.e m

theorem evaluate_smaller {j m : ℕ} (hj : j ≤ m) (x : Wire r m) :
    (d.reduce h j).e ((d.level h m).project j hj x) =
      lower hj ((d.ambient m).e x) :=
  evaluate d.marking d.M (d.basis h) hj x (eSat d.rho d.e)

theorem evaluate_full (m : ℕ) :
    ((d.reduce h m).e).comp ((d.level h m).project m le_rfl) = (d.ambient m).e := by
  apply AddMonoidHom.ext
  intro x
  exact (d.evaluate_smaller h le_rfl x).trans (same_level _ _)

end Integral

namespace Plan
variable {H : ℕ → Subgroup G} (p : Plan H q n)

def width (s : ℕ) := ∑ j, p.t.digits j s

/-- The full marking, the quotient maps at each depth, and the original
row on the source lattice. -/
structure QuotientMaps (r : ℕ) where
  source : ∀ s m, Action (H s) r m
  level : ∀ s m, Marking.Level (p.action s) r m
  induced : ∀ s m, ((p.action s m).e).comp ((level s m).project m le_rfl) = (source s m).e

abbrev Arrows (r t : ℕ) := ∀ s, Wire r (p.width s) →+ Wire t (p.width s)
abbrev Rows (r : ℕ) := ∀ s, Wire r (p.width s) →+ ZMod (2^(p.width s))

variable {p}
namespace QuotientMaps

def changeAction {H : Type*} [Group H] {A B : ∀ j, Action H q j} {m : ℕ}
    (e : A = B) (l : Marking.Level B r m) : Marking.Level A r m where
  rep := l.rep
  project := l.project
  onto := l.onto
  equivariant j hj g x := by rw [e]; exact l.equivariant _ _ _ _

def fromIntegral (a : ∀ s, Integral (H s) r)
    (h : ∀ s, ∃ hq : finrank ℚ_[2] (a s).space = q,
      ∀ j, p.action s j = (a s).reduce hq j) : p.QuotientMaps r := by
  choose hq he using h
  have ht (s) : p.action s = (a s).reduce (hq s) := funext (he s)
  refine ⟨fun s => (a s).ambient,fun s m => changeAction (ht s) ((a s).level (hq s) m),?_⟩
  intro s m
  change ((p.action s m).e).comp (((a s).level (hq s) m).project m le_rfl) = _
  rw [he s m]
  exact (a s).evaluate_full (hq s) m

variable (u : p.QuotientMaps r)

def original : p.Rows r := fun s => (u.source s _).e
def projection : p.Arrows r q := fun s => (u.level s _).project _ le_rfl

def reduced (p : Plan H q n) : p.Rows q := fun s => (p.action s _).e

theorem factors : (fun s => (reduced p s).comp (u.projection s)) = u.original :=
  funext fun s => u.induced s _

end QuotientMaps

/-- The functorial pushforward law of [Mon §5.1], for arbitrary additive
maps on the three wires. The same map acts on the two real copies. -/
structure Push (p : Plan H q n) (r : ℕ) (S : Type) where
  Source : Type
  Target : Type
  direct : p.Rows r → Source → S
  first : p.Arrows r q → Source → Target
  last : p.Rows q → Target → S
  functorial : ∀ (a : p.Arrows r q) (b : p.Rows q) (x : Source),
    last b (first a x) = direct (fun s => (b s).comp (a s)) x

theorem Push.factor {S : Type} (k : p.Push r S) (u : p.QuotientMaps r) (x : k.Source) :
    k.last (QuotientMaps.reduced p) (k.first u.projection x) = k.direct u.original x := by
  rw [k.functorial,u.factors]

end Plan
end TateToHodge.WireComparison
