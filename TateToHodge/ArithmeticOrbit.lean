import TateToHodge.Simultaneous
import TateToHodge.WireKernel
import TateToHodge.KernelHeight
import TateToHodge.Transverse

/-! # Lemma 3.3 from the return, orbit-span, and flag-state inputs

The sequence is taken after deleting the finitely many bad scales for the
fixed spread. No input is conditional on the failure of the lemma. The
comparison is requested only after the instructions and subbands have been
specified and the return budget has been verified. The upper and lower
measurements are of the same quotient state in packet zero.
-/

namespace TateToHodge.ArithmeticOrbit
open Module Filter Topology MulAction WireRows WireComparison ResidueGrid MovingKernel
open scoped TensorProduct

variable {G L V : Type*} [Group G] [Field L] [Algebra ℚ L] [AddCommGroup V]
  [Module L V] [MulAction G V] {H : ℕ → Subgroup G} {v : V}

/-- The comparison evaluates the augmented vector on the integral
marking. The last coordinate is unchanged under the action. -/
structure Data (L : Type*) [Field L] [Algebra ℚ L] [Module L V]
    (H : ℕ → Subgroup G) (v : V) where
  W : Type
  [norm : NormedAddCommGroup W]
  [inner : InnerProductSpace ℂ W]
  [finite : FiniteDimensional ℂ W]
  flag : Flag W
  cont : Continuous flag.conjugation
  decreasing : Antitone flag.filtration
  low : ∀ j ≤ -(flag.depth:ℤ), flag.filtration j = ⊤
  high : ∀ j > (flag.depth:ℤ), flag.filtration j = ⊥
  e : W →ₗ[ℂ] ℂ
  basis : Basis (Fin (finrank ℂ W)) ℂ W
  realBasis : ∀ j, flag.conjugation (basis j) = basis j
  lattice : ∀ i, Integral (H i) (finrank ℂ W)
  mark : V × L ↪ RationalOrbit.Row (finrank ℂ W) ℚ_[2]
  last : Module.Dual ℚ_[2] (RationalOrbit.Row (finrank ℂ W) ℚ_[2])
  normalized : ∀ y, last (mark (y,1)) = 1
  etale : ∀ i (g : H i), (lattice i).vector g = mark ((g : G) • v,1)
  K : ℕ → ℝ
  grows : Tendsto K atTop atTop
  integral : ∀ j, ∃ k : ℕ, K j = k
  above : ∀ i, 1 ≤ K i
  integralRow : ∀ j, ∃ z : ℤ, e (basis j) = (z:ℂ) ∧
    ∀ i, (lattice i).marking.coord j (lattice i).e = (z:ℤ_[2])
  orbitEstimate : ∀ A : ℕ → ℕ, (∀ i, KernelHeight.IntegralRow basis (A i) e) →
    Dyadic.Subpower K A →
    (∀ j, GenericFrame.Twist flag.filtration flag.depth j ≠
      GenericFrame.Twist flag.filtration flag.depth (j+1) → 0 ≤ j ∧ j ≤ 2*(flag.depth:ℤ)) →
    ∃ D : ℕ → Submodule ℚ (RationalOrbit.Row (finrank ℂ W) ℚ),
      (∀ i, RationalOrbit.over ℚ_[2] (D i) = (lattice i).space) ∧
      RationalOrbit.Small K D ∧ Dyadic.Subpower K (fun i => (lattice i).index)
  α₀ : ℝ
  pos : 0 < α₀
  lt : α₀ < 1
  threshold : ℕ → ℕ → ℝ
  base : Marking.Base
  chart : Plan.Distortion base
  err : ℕ → ℝ
  fast : FineSheet.Fast K err

attribute [instance] Data.norm Data.inner Data.finite

namespace Data
variable (d : Data L H v)

def N : ℕ := max 1 d.flag.depth

noncomputable def R₀ : ℝ := d.threshold (finrank ℂ d.W) d.N

noncomputable def R : ℝ := |d.R₀|+1

theorem band : 0 < d.R := by unfold R; positivity

theorem sufficient : d.R₀ < d.R :=
  (le_abs_self d.R₀).trans_lt (lt_add_one _)

theorem range : 1 ≤ d.N ∧
    GenericFrame.Range (QuotientLowerBound.twoStep d.e) (-(d.N:ℤ)) d.N ∧
    GenericFrame.Range d.flag.filtration (-(d.N:ℤ)) d.N := by
  have h : 1 ≤ d.N := le_max_left _ _
  have g : d.flag.depth ≤ d.N := le_max_right _ _
  refine ⟨h,⟨GenericFrame.decreasing (LinearMap.ker d.e),?_,?_⟩,
    d.decreasing,fun j hj => d.low j (by omega),fun j hj => d.high j (by omega)⟩
  · intro j hj
    simp [QuotientLowerBound.twoStep,show j ≤ 0 by omega]
  · intro j hj
    simp [QuotientLowerBound.twoStep,show ¬ j ≤ 0 by omega,show j ≠ 1 by omega]

/-- Apply [Mon, Theorem 6.1] to a fixed integral row. The uniform bound
is the maximum of the absolute coordinates, also for rank zero. -/
theorem estimate :
    ∃ D : ℕ → Submodule ℚ (RationalOrbit.Row (finrank ℂ d.W) ℚ),
      (∀ i, RationalOrbit.over ℚ_[2] (D i) = (d.lattice i).space) ∧
      RationalOrbit.Small d.K D ∧ Dyadic.Subpower d.K (fun i => (d.lattice i).index) := by
  choose z hz _ using d.integralRow
  let A := Finset.univ.sup (fun j => (z j).natAbs)
  apply d.orbitEstimate (fun _ => A) _ (KernelHeight.constant d.grows A)
  · exact fun j => GenericFrame.twist_indices ⟨d.decreasing,d.low,d.high⟩
  · intro i j
    have h : (z j).natAbs ≤ A := Finset.le_sup (f := fun j => (z j).natAbs) (Finset.mem_univ j)
    exact ⟨z j,by simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr h),hz j⟩

noncomputable def D := d.estimate.choose
noncomputable def rows (i : ℕ) := RationalOrbit.betti (d.D i) d.basis
noncomputable def B (i : ℕ) := (d.rows i).dualCoannihilator
noncomputable def q (i : ℕ) := finrank ℚ_[2] (d.lattice i).space

theorem over (i : ℕ) : RationalOrbit.over ℚ_[2] (d.D i) = (d.lattice i).space :=
  d.estimate.choose_spec.1 i

theorem sat (i : ℕ) (x : (d.lattice i).L) :
    x ∈ Saturation.sat (d.lattice i).M ↔
      (d.lattice i).coord x ∈ RationalOrbit.over ℚ_[2] (d.D i) := by
  rw [d.over]
  exact (d.lattice i).sat_iff _

theorem codim (i : ℕ) : finrank ℂ (d.W ⧸ d.B i) = d.q i := by
  unfold B rows q
  rw [RationalOrbit.codim,← d.over,RationalOrbit.rank]

theorem le_ker (i : ℕ) : d.B i ≤ LinearMap.ker d.e := by
  choose z hz he using d.integralRow
  have hm := (d.sat i _).mp (Saturation.le _ (Saturation.base (d.lattice i).rho (d.lattice i).e))
  have hv : (d.lattice i).coord (d.lattice i).e = fun j => (z j : ℚ_[2]) := by
    funext j
    change algebraMap ℤ_[2] ℚ_[2] ((d.lattice i).marking.coord j (d.lattice i).e) = _
    rw [he,map_intCast]
  rw [hv] at hm
  have h := RationalOrbit.member (d.D i) d.basis z hz hm
  exact fun x hx => (Submodule.mem_dualCoannihilator x).mp hx d.e h

theorem fixes {i : ℕ} (h : d.q i = 1) : H i ≤ stabilizer G v := by
  have he := Bands.rank_one_orbit_fixed (d.lattice i).vector (d.mark (v,1)) d.last
    h ⟨1,by rw [d.etale]; simp⟩ (d.normalized _) (fun g => by rw [d.etale]; exact d.normalized _)
  intro g hg
  exact congrArg Prod.fst (d.mark.injective ((d.etale i ⟨g,hg⟩).symm.trans (he ⟨g,hg⟩)))

/-- Once a marking depth has been chosen, use the return bound from (A1).
The threshold is allowed to depend on that depth parameter. -/
noncomputable def level (i q : ℕ) (h : d.q i = q) (m : ℕ) :=
  (d.lattice i).level h m

structure A1 where
  threshold : ℝ → ℕ
  atScale : ∀ ε : ℝ, 0 < ε → ∀ i, threshold ε ≤ i →
    ∀ q (h : d.q i = q),
    Marking.Placed d.base (d.level i q h (Marking.depth ε (d.K i))) (d.K i) d.α₀ (d.err i)

/-- Record the actual finite covering and point returned on the original
spread. Reindexing the scales changes their dependent types, so we use
heterogeneous equality, retaining the entire field and its marking. -/
def Origin (ret : d.A1) {q n : ℕ} (s : ℕ → ℕ) (p : Plan (H ∘ s) q n)
    (z : p.Sites d.base) : Prop :=
  ∀ i, ∃ (hi : ret.threshold p.t.ε ≤ s i) (hq : d.q (s i) = q),
    HEq (z.level i) (d.level (s i) q hq (Marking.depth p.t.ε (d.K (s i)))) ∧
    HEq (z.placed i) (ret.atScale p.t.ε p.t.eps (s i) hi q hq)

/-- The action on the finite wire must be that of this very quotient.
This condition does not compare any measured sizes. -/
def Prescribed {q n : ℕ} (s : ℕ → ℕ) (p : Plan (H ∘ s) q n) : Prop :=
  p.t.K = d.K ∘ s ∧
  p.t.r = finrank ℂ d.W ∧
  (∀ i, ∃ h : d.q (s i) = q,
    ∀ j, p.action i j = (d.lattice (s i)).reduce h j) ∧
  0 < n ∧ (∀ i, ∑ j, p.t.digits j i = Marking.depth (2*d.R) (d.K (s i)))

/-- Elimination in the same integral Betti marking gives the height and
the real structure needed for the residue argument. -/
theorem small_kernel : KernelHeight.SmallBasis d.basis d.K (fun i => d.B i) :=
  KernelHeight.annihilator d.basis (fun i => zero_lt_one.trans_le (d.above i)) d.grows
    (RationalOrbit.small_rows d.basis d.estimate.choose_spec.2.1)

theorem realB (i : ℕ) : ∀ x ∈ d.B i, d.flag.conjugation x ∈ d.B i :=
  KernelHeight.real_kernel d.basis d.small_kernel d.flag.conjugation d.realBasis i

/-- The quotient instructions on the full band are induced by the
original representation on the saturated orbit, even when this depth
exceeds the depth of the marking cover used to return. -/
noncomputable def maps {q n : ℕ} {s : ℕ → ℕ} {p : Plan (H ∘ s) q n}
    (h : d.Prescribed s p) : p.QuotientMaps (finrank ℂ d.W) :=
  Plan.QuotientMaps.fromIntegral (fun i => d.lattice (s i)) h.2.2.1

theorem realizes {q n : ℕ} {s : ℕ → ℕ} {p : Plan (H ∘ s) q n}
    (h : d.Prescribed s p) :
    WireComparison.Realizes p (d.maps h) d.basis (fun k => d.B (s k)) :=
  WireComparison.realizes (fun k => d.lattice (s k)) h.2.2.1 d.basis
    (fun k => d.D (s k)) (fun k => d.over (s k))

/-- Specialization of the simultaneous comparison and state laws. No
limit subspace or quotient rank equality is supplied here. -/
def A2 (ret : d.A1) : Prop :=
  ∀ q n (s : ℕ → ℕ), StrictMono s → ∀ p : Plan (H ∘ s) q n,
    ∀ hp : d.Prescribed s p,
    WireComparison.Realizes p (d.maps hp) d.basis (fun k => d.B (s k)) →
    (∀ i, ∃ k : ℕ, p.t.K i = k) →
    d.R₀ < d.R → 1 ≤ d.N →
    GenericFrame.Range (QuotientLowerBound.twoStep d.e) (-(d.N:ℤ)) d.N →
    GenericFrame.Range d.flag.filtration (-(d.N:ℤ)) d.N →
    KernelHeight.SmallBasis d.basis p.t.K (fun i => d.B (s i)) →
    p.Legal (d.maps hp) d.R₀ d.R →
    ∀ z : p.Sites d.base, d.Origin ret s p z →
    ∀ w : Window, z.Lifted w → ∀ list : p.Batch,
      Nonempty (Plan.Comparison w z d.chart d.flag d.e d.R (fun i => d.B (s i)) d.basis (d.maps hp) list)

theorem plan (ret : d.A1) {s : ℕ → ℕ} (hs : StrictMono s)
    {q : ℕ} (hr : ∀ i, d.q (s i) = q) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∃ n, ∃ p : Plan (H ∘ (s ∘ t)) q n,
      d.Prescribed (s ∘ t) p ∧ ∃ z : p.Sites d.base, d.Origin ret (s ∘ t) p z := by
  let r := finrank ℂ d.W
  obtain ⟨ε,α,_,_,hε,hgap,_,hu,_⟩ := PacketRates.exponents d.α₀ (r : ℝ) d.pos d.lt
  obtain ⟨n,hn,hd⟩ := exact_subdivision (2*d.R) ε (mul_pos (by norm_num) d.band) hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hs.tendsto_atTop.eventually
    ((eventually_ge_atTop (ret.threshold ε)).and (d.grows.eventually hd)))
  let t : ℕ → ℕ := fun i => i+N
  have ht : StrictMono t := strictMono_nat_of_lt_succ fun i => by simp [t]
  let u := s ∘ t
  have hq (i : ℕ) : d.q (u i) = q :=
    hr _
  choose a b hb hsmith using fun i => (d.lattice (u i)).select (hq i)
  choose widths bounds sums using fun i => (hN (t i) (Nat.le_add_left _ _)).2
  have hi : Dyadic.Subpower (d.K ∘ u) (fun i => 2^(∑ j, b i j)) := by
    simp_rw [hb]
    exact restriction d.estimate.choose_spec.2.2 (hs.comp ht)
  let lev (i : ℕ) := d.level (u i) q (hq i) (Marking.depth ε (d.K (u i)))
  let points (i : ℕ) := ret.atScale ε hε (u i)
    (hN (t i) (Nat.le_add_left _ _)).1 q (hq i)
  let schedule : Marking.Schedule q n := {
    K := d.K ∘ u
    tends := d.grows.comp (hs.comp ht).tendsto_atTop
    large := fun i => d.above _
    r := r
    α₀ := d.α₀
    pos := d.pos
    lt := d.lt
    ε := ε
    eps := hε
    budget := hgap.trans hu
    points := fun i => (points i).closed.point
    divisors := b
    index := hi
    digits := fun j i => widths i j
    bounded := fun j i => bounds i j }
  let p : Plan (H ∘ u) q n := {
    t := schedule
    action := fun i => (d.lattice (u i)).reduce (hq i)
    a := a
    normal := hsmith }
  exact ⟨t,ht,n,p,⟨rfl,rfl,fun i => ⟨hq i,fun _ => rfl⟩,hn,sums⟩,
    ⟨d.err ∘ u,d.fast.restrict (hs.comp ht),lev,points,fun _ => rfl⟩,
    fun i => ⟨(hN (t i) (Nat.le_add_left _ _)).1,hq i,HEq.rfl,HEq.rfl⟩⟩

theorem rank_one (hne : d.e ≠ 0) (hd : d.flag.filtration 1 ≤ LinearMap.ker d.e)
    (ret : d.A1) (laws : d.A2 ret)
    {s : ℕ → ℕ} (hs : StrictMono s) {q : ℕ}
    (hr : ∀ i, d.q (s i) = q) : q = 1 := by
  obtain ⟨t,ht,P,hP⟩ := MovingKernel.compact (fun i => d.B (s i))
  obtain ⟨u,hu,n,p,hp,z,hz⟩ := d.plan ret (hs.comp ht) (fun i => hr (t i))
  let a := s ∘ t ∘ u
  have ha : StrictMono a := hs.comp (ht.comp hu)
  have height : KernelHeight.SmallBasis d.basis p.t.K (fun i => d.B (a i)) := by
    rw [hp.1]
    exact KernelHeight.restrict d.basis d.small_kernel ha
  obtain ⟨w,hw⟩ := z.lifted
  have hi : ∀ i, ∃ k : ℕ, p.t.K i = k := by
    rw [hp.1]
    exact fun i => d.integral _
  have legal : p.Legal (d.maps hp) d.R₀ d.R := by
    apply Plan.legal d.R (d.maps hp) d.band d.sufficient
    intro i
    rw [hp.1]
    exact hp.2.2.2.2 i
  obtain ⟨comparison⟩ := laws q n a ha p hp (d.realizes hp) hi d.sufficient d.range.1 d.range.2.1 d.range.2.2
    height legal z hz w hw p.prescribed
  have red : Plan.Reduces (Plan.QuotientMaps.reduced p) p.original :=
    Plan.original_reduces (fun i => d.lattice (a i)) hp.2.2.1
  have sm : Plan.SmallReduction d.basis d.e (d.maps hp).original := by
    apply Plan.original_small (fun i => d.lattice (a i)) hp.2.2.1
    intro j
    obtain ⟨z,hz,he⟩ := d.integralRow j
    exact ⟨z,hz,fun i => he (a i)⟩
  let m := comparison.measurements red sm d.decreasing
  have hq (i : ℕ) : finrank ℂ (d.W ⧸ d.B (a i)) = q :=
    (d.codim _).trans (hr (t (u i)))
  have hconv : Tendsto (fun i => proj (d.B (a i))) atTop (𝓝 P) :=
    hP.comp hu.tendsto_atTop
  have lb := lower_bound d.flag d.decreasing d.low d.high d.cont
    (fun i => d.realB (a i)) hne (fun i => d.le_ker (a i)) hq hconv m.grid
  have hpos := quotient_pos d hne (a 0)
  rw [hq] at hpos
  exact Bands.rank_eq_one_of_size_gap d.R m.grid.η₀ _ q hpos m.grid.positive lb
    (m.upper hd)
where
  quotient_pos (z : Data L H v) (hne' : z.e ≠ 0) (i : ℕ) : 1 ≤ finrank ℂ (z.W ⧸ z.B i) := by
    rw [← QuotientLowerBound.quotient_kernel_finrank z.e hne' _ (z.le_ker i)]
    exact Nat.succ_pos _

theorem HLorbit (hne : d.e ≠ 0) (hd : d.flag.filtration 1 ≤ LinearMap.ker d.e)
    (ret : d.A1) (laws : d.A2 ret) :
    ∀ᶠ i in atTop, H i ≤ stabilizer G v := by
  by_contra h
  have hf : ∃ᶠ i in atTop, ¬ H i ≤ stabilizer G v :=
    fun hn => h (hn.mono fun _ hi => not_not.mp hi)
  obtain ⟨s,hs,hw⟩ := extraction_of_frequently_atTop hf
  obtain ⟨q,t,ht,hr⟩ := PacketOrbit.constant_subsequence (d := finrank ℚ_[2] (RationalOrbit.Row (finrank ℂ d.W) ℚ_[2]))
    (fun i => d.q (s i)) (fun _ => Submodule.finrank_le _)
  have hq := d.rank_one hne hd ret laws (hs.comp ht) hr
  have h₁ := (hr 0).trans hq
  exact hw (t 0) (d.fixes (i := s (t 0)) h₁)

end Data

structure Inputs (L : Type*) [Field L] [Algebra ℚ L] [Module L V]
    (H : ℕ → Subgroup G) (v : V) where
  data : Data L H v
  nonzero : data.e ≠ 0
  hodge : data.flag.filtration 1 ≤ LinearMap.ker data.e
  returns : data.A1
  laws : data.A2 returns

theorem fixed (d : Inputs L H v) :
    ∀ᶠ i in atTop, H i ≤ stabilizer G v :=
  d.data.HLorbit d.nonzero d.hodge d.returns d.laws

end TateToHodge.ArithmeticOrbit
