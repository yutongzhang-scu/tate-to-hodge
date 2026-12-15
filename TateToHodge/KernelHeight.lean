import TateToHodge.WireRows

/-! # Height of the annihilator in the marked lattice

We clear a separate denominator for each of the bounded rows supplied by
Mon 6.1. To intersect a space with the next kernel we use the integral
operation x ↦ f(u) x - f(x) u. The pivot u can change at every scale.
Only the ambient rank and the number of rows occur in the recursion.
-/
noncomputable section
namespace TateToHodge.KernelHeight
open Module Submodule Filter Topology Finset Dyadic

variable {K : ℕ → ℝ} {u v : ℕ → ℕ}

theorem constant (hk : Tendsto K atTop atTop) (c : ℕ) :
    Subpower K (fun _ => c) := by
  intro ε he
  exact ((tendsto_rpow_atTop he).comp hk).eventually (eventually_ge_atTop (c : ℝ))

theorem mul (hk : ∀ i, 0 < K i) (hu : Subpower K u) (hv : Subpower K v) :
    Subpower K (fun i => u i * v i) := by
  intro ε he
  filter_upwards [hu (ε/2) (half_pos he),hv (ε/2) (half_pos he)] with i h g
  rw [Nat.cast_mul]
  exact (mul_le_mul h g (by positivity) (Real.rpow_nonneg (hk i).le _)).trans_eq
    (by rw [← Real.rpow_add (hk i),add_halves])

theorem add (hk : ∀ i, 0 < K i) (ht : Tendsto K atTop atTop)
    (hu : Subpower K u) (hv : Subpower K v) : Subpower K (fun i => u i + v i) := by
  have hmax : Subpower K (fun i => max (u i) (v i)) := by
    intro ε he
    filter_upwards [hu ε he,hv ε he] with i h g
    simpa using max_le h g
  intro ε he
  filter_upwards [mul hk (constant ht 2) hmax ε he] with i h
  exact (Nat.cast_le.mpr (show u i + v i ≤ 2 * max (u i) (v i) by omega)).trans h

theorem power (hk : ∀ i, 0 < K i) (ht : Tendsto K atTop atTop)
    (hu : Subpower K u) (n : ℕ) : Subpower K (fun i => u i ^ n) := by
  induction n with
  | zero => simpa using constant ht 1
  | succ n ih => simpa only [pow_succ] using mul hk ih hu

variable {r : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
   (b : Basis (Fin r) ℂ W) {A B : ℕ} {x y : W} {f : Dual ℂ W}

/-- Coordinates in the fixed lattice, with no rational rescaling. -/
def Box (B : ℕ) (x : W) := ∀ i, ∃ z : ℤ, |z| ≤ B ∧ b.coord i x = (z:ℂ)

def IntegralRow (A : ℕ) (f : Dual ℂ W) :=
  ∀ i, ∃ z : ℤ, |z| ≤ A ∧ f (b i) = (z:ℂ)

/-- Representatives need not be in lowest terms. -/
def RationalRow (A : ℕ) (f : Dual ℂ W) :=
  ∀ i, ∃ (z : ℤ) (d : ℕ), |z| ≤ A ∧ 0 < d ∧ d ≤ A ∧ f (b i) = (z:ℂ) / d

theorem clear (h : RationalRow b A f) :
    ∃ g : Dual ℂ W, IntegralRow b (A * A^r) g ∧ LinearMap.ker g = LinearMap.ker f := by
  choose z d hz hd ha he using h
  let D := ∏ i, d i
  have hp : 0 < D := prod_pos fun i _ => hd i
  have hu : D ≤ A^r := by
    simpa [D] using prod_le_prod (s := univ) (f := d) (g := fun _ => A)
      (fun i _ => Nat.zero_le _) (fun i _ => ha i)
  have hn : (D:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  refine ⟨(D:ℂ) • f,?_,by ext w; simp [LinearMap.mem_ker,hn]⟩
  intro i
  let c := ∏ j ∈ univ.erase i, d j
  have hc : c * d i = D := prod_erase_mul _ _ (mem_univ i)
  have hh : c ≤ A^r := (Nat.le_mul_of_pos_right c (hd i)).trans (hc.le.trans hu)
  refine ⟨z i * c,?_,?_⟩
  · rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg c),Nat.cast_mul]
    exact mul_le_mul (hz i) (by exact_mod_cast hh) (by positivity) (by positivity)
  · have hi : (d i:ℂ) ≠ 0 := by exact_mod_cast (hd i).ne'
    rw [LinearMap.smul_apply,smul_eq_mul,he,← hc,Nat.cast_mul,Int.cast_mul,Int.cast_natCast]
    field_simp
    ring

theorem eval (hf : IntegralRow b A f) (hx : Box b B x) :
    ∃ z : ℤ, |z| ≤ ↑(r * (B * A)) ∧ f x = (z:ℂ) := by
  choose a ha ea using hf
  choose t ht et using hx
  refine ⟨∑ i, t i * a i,?_,?_⟩
  · apply (abs_sum_le_sum_abs _ _).trans
    have hh : ∀ i, |t i * a i| ≤ (B:ℤ) * A := fun i => by
      rw [abs_mul]
      exact mul_le_mul (ht i) (ha i) (abs_nonneg _) (by positivity)
    simpa using sum_le_sum (s := univ) (fun i _ => hh i)
  · calc
      f x = f (∑ i, b.coord i x • b i) := congrArg f (b.sum_repr x).symm
      _ = _ := by simp [map_sum,et,ea]

def nextBound (r A B : ℕ) := B + (r * (B * A)) * B + (r * (B * A)) * B

theorem eliminate (hf : IntegralRow b A f) (hx : Box b B x) (hy : Box b B y) :
    Box b (nextBound r A B) (f x • y - f y • x) := by
  obtain ⟨a,ha,ea⟩ := eval b hf hx
  obtain ⟨c,hc,ec⟩ := eval b hf hy
  intro i
  obtain ⟨u,hu,eu⟩ := hx i
  obtain ⟨v,hv,ev⟩ := hy i
  refine ⟨a*v-c*u,?_,by simp only [map_sub,map_smul,smul_eq_mul,ea,ec,eu,ev,Int.cast_sub,Int.cast_mul]⟩
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  have h₁ := mul_le_mul ha hv (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul hc hu (abs_nonneg _) (by positivity)
  unfold nextBound
  push_cast at *
  linarith

def Generated (B : ℕ) (P : Submodule ℂ W) :=
  P ≤ span ℂ {x | x ∈ P ∧ Box b B x}

theorem intersect {P : Submodule ℂ W} (hP : Generated b B P)
    (hf : IntegralRow b A f) :
    Generated b (nextBound r A B) (P ⊓ LinearMap.ker f) := by
  let Q := P ⊓ LinearMap.ker f
  let S := span ℂ {x | x ∈ Q ∧ Box b (nextBound r A B) x}
  by_cases ht : ∃ u ∈ P, Box b B u ∧ f u ≠ 0
  · obtain ⟨u,hu,hs,hn⟩ := ht
    let g : W →ₗ[ℂ] W := f u • LinearMap.id - f.smulRight u
    have h : P ≤ S.comap g := by
      apply hP.trans
      rw [span_le]
      rintro y ⟨hy,hb⟩
      change f u • y - f y • u ∈ S
      apply subset_span
      refine ⟨⟨P.sub_mem (P.smul_mem _ hy) (P.smul_mem _ hu),?_⟩,eliminate b hf hs hb⟩
      apply LinearMap.mem_ker.mpr
      rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
    intro y hy
    have hh : f u • y - f y • u ∈ S := h hy.1
    rw [LinearMap.mem_ker.mp hy.2,zero_smul,sub_zero] at hh
    exact (S.smul_mem_iff hn).mp hh
  · push_neg at ht
    intro y hy
    apply (show P ≤ S from ?_) hy.1
    apply hP.trans
    apply span_mono
    rintro x ⟨hx,hb⟩
    refine ⟨⟨hx,LinearMap.mem_ker.mpr (ht x hx hb)⟩,fun i => ?_⟩
    obtain ⟨z,hz,he⟩ := hb i
    exact ⟨z,hz.trans (by exact_mod_cast (show B ≤ nextBound r A B by unfold nextBound; omega)),he⟩

def bound (r A : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => nextBound r (A * A^r) (bound r A n)

theorem small_bound (hk : ∀ i, 0 < K i) (ht : Tendsto K atTop atTop)
    (hu : Subpower K u) (q : ℕ) : Subpower K (fun i => bound r (u i) q) := by
  induction q with
  | zero => exact constant ht 1
  | succ n ih =>
    have h := mul hk (mul hk (constant ht r) (mul hk ih (mul hk hu (power hk ht hu r)))) ih
    exact add hk ht (add hk ht ih h) h

theorem initial : Generated b 1 ⊤ := by
  unfold Generated
  conv_lhs => rw [← b.span_eq]
  apply span_mono
  rintro _ ⟨i,rfl⟩
  refine ⟨mem_top,fun j => ?_⟩
  by_cases hij : i = j
  · subst j
    exact ⟨1,by norm_num,by simp⟩
  · exact ⟨0,by norm_num,by simp [hij,Ne.symm hij]⟩

theorem system {q : ℕ} (f : Fin q → Dual ℂ W)
    (hr : ∀ i, RationalRow b A (f i)) :
    Generated b (bound r A q) (⨅ i, LinearMap.ker (f i)) := by
  induction q with
  | zero => rw [iInf_of_empty]; exact initial b
  | succ q ih =>
    obtain ⟨g,hg,he⟩ := clear b (hr 0)
    have hi := intersect b (ih (fun i => f i.succ) (fun i => hr i.succ)) hg
    have hh : (⨅ i, LinearMap.ker (f i)) =
        (⨅ i : Fin q, LinearMap.ker (f i.succ)) ⊓ LinearMap.ker (f 0) := by
      ext x
      simp only [Submodule.mem_iInf,Submodule.mem_inf]
      exact ⟨fun h => ⟨fun i => h _,h 0⟩,fun h i => Fin.cases h.2 h.1 i⟩
    rw [hh,← he]
    exact hi

/-- Rational row spaces in the Betti marking. Zero rows may be added
to handle variations in the dimension, always at most r. -/
def SmallRows (K : ℕ → ℝ) (D : ℕ → Submodule ℂ (Dual ℂ W)) :=
  ∃ u : ℕ → ℕ, Subpower K u ∧ ∀ i,
    ∃ f : Fin r → Dual ℂ W, span ℂ (Set.range f) = D i ∧ ∀ j, RationalRow b (u i) (f j)

def SmallBasis (K : ℕ → ℝ) (E : ℕ → Submodule ℂ W) :=
  ∃ u : ℕ → ℕ, Subpower K u ∧ ∀ i, ∃ s : Set W,
    LinearIndependent ℂ (Subtype.val : s → W) ∧ span ℂ s = E i ∧ ∀ x ∈ s, Box b (u i) x

theorem annihilator (hk : ∀ i, 0 < K i) (ht : Tendsto K atTop atTop)
    {D : ℕ → Submodule ℂ (Dual ℂ W)} (hd : SmallRows b K D) :
    SmallBasis b K (fun i => (D i).dualCoannihilator) := by
  obtain ⟨u,hu,hf⟩ := hd
  refine ⟨fun i => bound r (u i) r,small_bound hk ht hu r,fun i => ?_⟩
  obtain ⟨f,hs,hr⟩ := hf i
  have he : (⨅ j, LinearMap.ker (f j)) = (D i).dualCoannihilator := by
    rw [← hs]
    ext x
    simp only [Submodule.mem_iInf,LinearMap.mem_ker,mem_dualCoannihilator]
    constructor
    · intro h g hg
      induction hg using Submodule.span_induction with
      | mem y hy => obtain ⟨j,rfl⟩ := hy; exact h j
      | zero => rfl
      | add a b _ _ ha hb => simp [ha,hb]
      | smul c a _ ha => simp [ha]
    · exact fun h j => h _ (subset_span (Set.mem_range_self _))
  have hg := system b f hr
  rw [he] at hg
  let S := {x | x ∈ (D i).dualCoannihilator ∧ Box b (bound r (u i) r) x}
  obtain ⟨s,hss,heq,hli⟩ := exists_linearIndependent ℂ S
  exact ⟨s,hli,heq.trans (le_antisymm (span_le.mpr (fun _ hx => hx.1)) hg),
    fun _ hx => (hss hx).2⟩

theorem real_kernel {E : ℕ → Submodule ℂ W} (h : SmallBasis b K E)
    {σ : ℂ →+* ℂ} (c : W →ₛₗ[σ] W) (hc : ∀ j, c (b j) = b j) (i : ℕ) :
    ∀ x ∈ E i, c x ∈ E i := by
  obtain ⟨u,_,hs⟩ := h
  obtain ⟨s,_,he,hb⟩ := hs i
  have hi : E i ≤ (E i).comap c := by
    conv_lhs => rw [← he]
    apply span_le.mpr
    intro x hx
    change c x ∈ E i
    have heq : c x = x := by
      have h₁ : (∑ j, b.coord j x • b j) = x := b.sum_repr x
      calc
        _ = c (∑ j, b.coord j x • b j) := congrArg c h₁.symm
        _ = ∑ j, b.coord j x • b j := by
          rw [map_sum]
          refine sum_congr rfl fun j _ => ?_
          obtain ⟨z,_,hz⟩ := hb x hx j
          rw [map_smulₛₗ,hc,hz,map_intCast]
        _ = x := h₁
    rw [heq,← he]
    exact subset_span hx
  exact fun _ hx => hi hx

theorem restrict {E : ℕ → Submodule ℂ W} (h : SmallBasis b K E)
    {s : ℕ → ℕ} (hs : StrictMono s) : SmallBasis b (K ∘ s) (E ∘ s) := by
  obtain ⟨u,hu,he⟩ := h
  exact ⟨u ∘ s,WireRows.restriction hu hs,fun i => he (s i)⟩

end TateToHodge.KernelHeight
