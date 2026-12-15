import TateToHodge.GridScale
import TateToHodge.MarkingCover
import TateToHodge.PacketExtension
import TateToHodge.SubbandMaps

/-! # Simultaneous comparison on prescribed subbands
The choice in [Mon, 5.5] is a single embedding in each packet. The selected
measurements are at the moving points. The estimates (5.1), (5.2), (5.3)
apply to the frozen states. We pass from one to the other by 5.2(2).
-/
noncomputable section
namespace TateToHodge.WireComparison.Plan
open Module Filter Topology Finset Marking NumberPackets WireRows ResidueGrid Dyadic
variable {G : Type*} [Group G] {H : ℕ → Subgroup G} {n q : ℕ}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {b : Base} (p : Plan H q n)

/-- The orbit and the point used to compute the height and degree in the
schedule also determine the packet membership tests and finite transport. -/
structure Sites (b : Base) where
  err : ℕ → ℝ
  fast : FineSheet.Fast p.t.K err
  level : ∀ s, Level (p.action s) p.t.r (depth p.t.ε (p.t.K s))
  placed : ∀ s, Placed b (level s) (p.t.K s) p.t.α₀ (err s)
  schedule : ∀ s, (placed s).closed.point = p.t.points s

variable {p}

namespace Sites
variable (d : p.Sites b)

abbrev point (s : ℕ) := (d.placed s).closed

def label (s : ℕ) (i : Option (Fin q)) : (d.level s).Orbit :=
  (d.level s).label (i.elim 1 (p.a s))

def packet (s : ℕ) (i : Option (Fin q)) := (d.point s).packet (d.label s i)

def coord (s : ℕ) (σ : Emb (d.point s).F) : Fin b.n → ℂ :=
  fun j => σ ((d.point s).z j)

theorem nonempty (s : ℕ) (i : Option (Fin q)) : (d.packet s i).Nonempty :=
  (d.point s).populated _

theorem uniform : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in atTop,
    ∀ i σ, σ ∈ d.packet s i → dist (d.coord s σ) b.x < ε := by
  intro ε he
  filter_upwards [(d.fast.tendsto p.t.tends).eventually (gt_mem_nhds he)] with s hs
  exact fun i σ h => ((d.point s).near (d.label s i) σ h).trans_lt hs

/-- Exactly the numerical hypotheses (5.4), now for the height and
absolute masses of the selected labels. -/
theorem admissible (h : Marking.Ready p.t) :
    ∃ α lo hi : ℝ, 0 < α ∧ α < 1 ∧ max (7/10) ((1+α)/2) < lo ∧ lo < hi ∧ hi < 1 ∧
      ∀ s i, 1 + height (d.point s).z + Real.log (p.t.K s) ≤
        mass (d.packet s i) * p.t.K s ^ α := by
  obtain ⟨α,lo,hi,ha,hb,hl,hm,hh,hc⟩ := h
  refine ⟨α,lo,hi,ha,hb,hl,hm,hh,fun s i => ?_⟩
  have he := hc s
  rw [← d.schedule] at he
  exact he.trans (mul_le_mul_of_nonneg_right ((d.point s).lower (d.label s i))
    (Real.rpow_nonneg (zero_le_one.trans (p.t.large s)) _))

/-- At every finite extension of the residue field the absolute masses
are preserved. The common field and all relative embeddings are retained. -/
structure Lifted (w : Window) : Prop where
  ready : ∀ s, NumberPackets.Ready (d.packet s) (d.point s).z (p.t.K s) w.α
  over : ∀ s (u : NumberPackets.Extension (d.point s).F) i τ, τ ∈ u.packet (d.packet s) i →
    ∀ t : b.E, τ (algebraMap _ u.L ((d.point s).base t)) = (t : ℂ)
  uniform : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in atTop, ∀ (u : NumberPackets.Extension (d.point s).F) i τ,
    τ ∈ u.packet (d.packet s) i → dist (u.coord (d.point s).z τ) b.x < ε

theorem lifted : ∃ w : Window, d.Lifted w := by
  obtain ⟨α,lo,hi,ha,hb,hl,hm,hh,hc⟩ := d.admissible (Marking.ready p.t)
  refine ⟨⟨α,lo,hi,ha,hb,hl,hm,hh⟩,fun s => NumberPackets.ready _ _ (d.nonempty s) (hc s),
    fun s u i τ ht => (d.point s).over _ _ ((u.criterion (d.packet s) i τ).mp ht),?_⟩
  intro ε he
  filter_upwards [d.uniform ε he] with s hs
  exact NumberPackets.refined (d.packet s) (d.point s).z (P := fun _ x => dist x b.x < ε) hs

/-- The embedding in packet zero is shared by all rows. The path to a
selected lift is shared by all measurements at that lift. -/
structure Selection (w : Window) where
  extension : ∀ s, NumberPackets.Extension (d.point s).F
  lift : ∀ s, Option (Fin q) → Emb (extension s).L
  member : ∀ s i, lift s i ∈ (extension s).packet (d.packet s) i
  scale : GridScale w

namespace Selection
variable {d} {w : Window} (c : d.Selection w)

def pick (s : ℕ) (i : Option (Fin q)) : Emb (d.point s).F :=
  (c.lift s i).restrictDomain (d.point s).F

theorem mem (s : ℕ) (i : Option (Fin q)) : c.pick s i ∈ d.packet s i :=
  ((c.extension s).criterion _ _ _).mp (c.member s i)

def path (s : ℕ) (i : Fin q) : H s :=
  (d.placed s).between (c.pick s none) (c.pick s (some i))

theorem marking (s : ℕ) (i : Fin q) :
    (d.level s).label (c.path s i) = d.label s (some i) :=
  (d.placed s).label_between (c.mem s none) (c.mem s (some i))

def pair (s : ℕ) (i : Fin q) : (d.point s).fiber.Pair (p.a s i) where
  source := number _ (c.pick s none)
  target := number _ (c.pick s (some i))
  start := Finset.mem_map.mpr ⟨_,c.mem s none,rfl⟩
  finish := Finset.mem_map.mpr ⟨_,c.mem s (some i),rfl⟩
  path := c.path s i
  lift := c.marking s i

def transported (i : Fin q) (j : Fin n) (u : p.Instruction j) : p.Instruction j :=
  fun s => (p.action s _).transported (u s) (c.path s i)

theorem match_row (i : Fin q) (j : Fin n) :
    c.transported i j (p.initial i j) = p.original j := by
  funext s
  exact (d.point s).fiber.transfer (c.pair s i) (p.t.bounded j s)

def selected (i : Option (Fin q)) (s : ℕ) := d.coord s (c.pick s i)

theorem near (i : Option (Fin q)) (s : ℕ) :
    dist (c.selected i s) b.x ≤ d.err s := (d.point s).near _ _ (c.mem s i)

theorem tendsto (i : Option (Fin q)) : Tendsto (c.selected i) atTop (𝓝 b.x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [d.uniform ε he] with s hs
  exact hs i _ (c.mem s i)

end Selection
end Sites

/-- Polynomial and Hodge flags on the same fixed chart. The distance bound
is local and independent of every later choice of scale, row and grid. -/
structure Distortion (b : Base) where
  active : (Fin b.n → ℂ) → ℝ
  dormant : (Fin b.n → ℂ) → ℝ
  C : ℝ
  nonneg : 0 ≤ C
  localBound : ∀ᶠ z in 𝓝 b.x, z ∈ b.locus →
    active z ≤ C * dist z b.x ∧ dormant z ≤ C * dist z b.x

variable {d : p.Sites b} {w : Window}

theorem Sites.Selection.close (c : d.Selection w) (a : Distortion b) (i : Option (Fin q))
    {C₀ ε : ℝ} (hc : 0 < C₀) (he : 0 < ε) :
    FineSheet.Close p.t.K c.scale.β (a.active ∘ c.selected i) (a.dormant ∘ c.selected i) C₀ ε := by
  apply d.fast.close p.t.tends (Eventually.of_forall c.scale.upper) (C := a.C) _ hc he
  filter_upwards [(c.tendsto i).eventually a.localBound] with s hs
  obtain ⟨h₁,h₂⟩ := hs ((d.point s).inBase _ _ (c.mem s i))
  have h := mul_le_mul_of_nonneg_left (c.near i s) a.nonneg
  exact ⟨h₁.trans h,h₂.trans h⟩

/-- Instructions are additively linear on each copy of the wire. -/
def AdditiveRow (j : Fin n) (u : p.Instruction j) : Prop :=
  ∀ s x y, u s (x+y) = u s x + u s y

theorem initial_additive (i : Fin q) (j : Fin n) :
    AdditiveRow (p := p) j (p.initial i j) := by
  intro s x y
  simp only [initial,Action.row,Action.additive,map_add]

/-- Common output of the external flag calculus and simultaneous comparison.
The laws for grading and row estimates are for the frozen states. The last
field compares the *moving* flags with the actual arithmetic transport. -/
structure Comparison (w : Window) (d : p.Sites b) (a : Distortion b) (f : Flag W)
    (e : W →ₗ[ℂ] ℂ) (R : ℝ) (E : ℕ → Submodule ℂ W) {r : ℕ} (bW : Basis (Fin r) ℂ W)
    (u : p.QuotientMaps r) (list : p.Batch) where
  choice : d.Selection w
  grid : Grid E e f.depth q R
  subband : Fin n → ℝ
  grading : grid.value f.filtration = ∑ j, subband j
  frozen : Option (Fin q) → ∀ j, p.Instruction j → ℝ
  moving : Option (Fin q) → ∀ j, p.Instruction j → ℝ
  columns : ∀ j (u : Fin q → p.Instruction j),
    (∀ i, AdditiveRow (p := p) j (u i)) →
    Subpower p.t.K (fun s => Nat.card (Null (fun x => fun i => u i s x))) →
    subband j ≤ ∑ i, frozen none j (u i)
  S : Type
  [order : PartialOrder S]
  size : S → ℝ
  mono : Monotone size
  maps : p.Push r S
  state : Fin q → maps.Source
  line : Fin q → S
  restrictRows : ∀ (a : p.Rows q) (g : ∀ j, p.Instruction j), Reduces a g →
    ∀ i, (∑ j, frozen (some i) j (g j)) ≤ size (maps.last a (maps.first u.projection (state i)))
  push : ∀ (g : W →ₗ[ℂ] ℂ) (a : p.Rows r), SmallReduction bW g a →
    Preserves (QuotientLowerBound.twoStep e) g → Preserves f.filtration g →
      ∀ i, maps.direct a (state i) ≤ line i
  η : Fin q → ℝ
  formula : ∀ i, size (line i) = Bands.measuredSize R (η i) 1 0 0
  C₀ : ℝ
  ε : ℝ
  posC : 0 < C₀
  posε : 0 < ε
  stability : ∀ i, FineSheet.Close p.t.K choice.scale.β
    (a.active ∘ choice.selected i) (a.dormant ∘ choice.selected i) C₀ ε →
    moving i = frozen i
  simultaneous : ∀ i z, moving none (list.band z) (list.read z) =
    moving (some i) (list.band z) (choice.transported i (list.band z) (list.read z))

variable {a : Distortion b} {f : Flag W} {e : W →ₗ[ℂ] ℂ} {R : ℝ} {E : ℕ → Submodule ℂ W}

def Comparison.measurements {r : ℕ} {u : p.QuotientMaps r} {bW : Basis (Fin r) ℂ W}
    (t : Comparison w d a f e R E bW u p.prescribed)
    (red : Reduces (QuotientMaps.reduced p) p.original)
    (small : SmallReduction bW e u.original) (anti : Antitone f.filtration) :
    p.Measurements f e R E where
  grid := t.grid
  part := t.subband
  atBase := t.frozen none
  atLift i := t.frozen (some i)
  grading := t.grading
  column j h := t.columns j (fun i => p.initial i j) (fun i => initial_additive i j) h
  simultaneous i j := by
    have he : t.moving none j (p.initial i j) =
        t.moving (some i) j (t.choice.transported i j (p.initial i j)) :=
      t.simultaneous i (i,j)
    have hs (k) := t.stability k (t.choice.close a k t.posC t.posε)
    rw [hs,hs,t.choice.match_row] at he
    rw [p.cancels]
    exact he
  S := t.S
  order := t.order
  size := t.size
  mono := t.mono
  row i := t.maps.direct u.original (t.state i)
  line := t.line
  restriction i := (t.restrictRows _ _ red i).trans_eq (congrArg t.size (t.maps.factor u (t.state i)))
  push hF hG := t.push e u.original small (preserves (by
    intro i j hij
    unfold QuotientLowerBound.twoStep
    split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | omega) _ hF)
    (preserves anti _ hG)
  η := t.η
  formula := t.formula

end TateToHodge.WireComparison.Plan
