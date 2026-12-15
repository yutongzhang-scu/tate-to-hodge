import TateToHodge.WireRows
import TateToHodge.BoundedFrames

/-! # Section 3, residues on a converging sequence of kernels
The inputs are monotonicity, the grid length, and the weight-zero
specialization of the flag-state residue rule of [Mon, 5.2]. The residue
uses two simultaneous bases with uniformly bounded changes of basis. Its arguments
are eventual dimensions at the finite scales, with no limiting kernel
in the data. -/
namespace TateToHodge.ResidueGrid
open Module Filter Topology Finset MovingKernel Bands QuotientLowerBound

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W]

abbrev Flag (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W] :=
  Semilinear.OpposedFlag (K := ℂ) (V := W)

noncomputable def dormant (N q : ℕ) (A : Submodule ℂ W) (F : ℤ → Submodule ℂ W) :=
  (∑ j ∈ Icc (1-(N:ℤ)) (N:ℤ), (finrank ℂ ((F j).map A.mkQ) : ℝ)) - (N:ℝ) * q

noncomputable def active (A : Submodule ℂ W) (e : W →ₗ[ℂ] ℂ) :=
  Difference.indexOn {1} (fun j => (twoStep e j).map A.mkQ)

/-- Finite summation by parts, retaining both endpoints. -/
theorem summation (d : ℤ → ℝ) (N : ℕ) :
    (∑ j ∈ Icc (-(N:ℤ)) (N:ℤ), (j:ℝ) * (d j - d (j+1))) =
      (∑ j ∈ Icc (1-(N:ℤ)) (N:ℤ), d j) - (N:ℝ) * d (-(N:ℤ))
        - (N:ℝ) * d ((N:ℤ)+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have eq (k : ℤ) (hk : k = 0 ∨ k = 1) :
        Icc (k-((N+1:ℕ):ℤ)) ((N+1:ℕ):ℤ) =
          insert (k-((N+1:ℕ):ℤ)) (insert ((N+1:ℕ):ℤ) (Icc (k-(N:ℤ)) (N:ℤ))) := by
      ext j
      simp only [mem_Icc, mem_insert]
      omega
    have hleft (k : ℤ) (hk : k = 0 ∨ k = 1) :
        k-((N+1:ℕ):ℤ) ∉ insert ((N+1:ℕ):ℤ) (Icc (k-(N:ℤ)) (N:ℤ)) := by
      simp only [mem_insert, mem_Icc, not_or]
      omega
    have hright (k : ℤ) : ((N+1:ℕ):ℤ) ∉ Icc (k-(N:ℤ)) (N:ℤ) := by
      simp
    have e0 := eq 0 (.inl rfl)
    have l0 := hleft 0 (.inl rfl)
    have r0 := hright 0
    simp only [zero_sub] at e0 l0 r0
    rw [e0, sum_insert l0, sum_insert r0, eq 1 (.inr rfl),
      sum_insert (hleft 1 (.inr rfl)), sum_insert (hright 1), ih,
      show 1 - ((N+1:ℕ):ℤ) = -(N:ℤ) by omega,
      show -((N+1:ℕ):ℤ)+1 = -(N:ℤ) by omega]
    push_cast
    ring

/-- The quotient by the next filtration step, with its actual dimension. -/
noncomputable def graded (J : Finset ℤ) (A : Submodule ℂ W) (F : ℤ → Submodule ℂ W) :=
  let D := fun j => (F j).map A.mkQ
  ∑ j ∈ J, (j:ℝ) * (finrank ℂ ((D j) ⧸ ((D (j+1)).comap (D j).subtype)) : ℝ)

theorem active_graded (A : Submodule ℂ W) (e : W →ₗ[ℂ] ℂ) :
    graded {0,1} A (twoStep e) = active A e := by
  have anti : Antitone (twoStep e) := by
    intro i j h
    unfold twoStep
    split_ifs <;> first | exact bot_le | exact le_top | exact le_rfl | omega
  unfold graded active
  dsimp only
  rw [← Difference.indexOn_eq_graded _ _ (fun _ _ hij => Submodule.map_mono (anti hij))]
  simp [Difference.indexOn]

theorem dormant_graded (N q : ℕ) (A : Submodule ℂ W) (F : ℤ → Submodule ℂ W)
    (ha : Antitone F) (hl : ∀ j ≤ -(N:ℤ), F j = ⊤)
    (hu : ∀ j > (N:ℤ), F j = ⊥) (hq : finrank ℂ (W ⧸ A) = q) :
    graded (Icc (-(N:ℤ)) (N:ℤ)) A F = dormant N q A F := by
  unfold graded dormant
  dsimp only
  rw [← Difference.indexOn_eq_graded _ _ (fun _ _ hij => Submodule.map_mono (ha hij))]
  unfold Difference.indexOn
  rw [summation (fun j => (finrank ℂ ((F j).map A.mkQ) : ℝ)) N]
  rw [hl _ le_rfl, hu _ (by omega), Submodule.map_top, Submodule.range_mkQ]
  simp [hq]

/-- Only flags within the bounded range of the comparison are tested. -/
def Valid (N : ℕ) (F : ℤ → Submodule ℂ W) : Prop :=
  Antitone F ∧ (∀ j ≤ -(N:ℤ), F j = ⊤) ∧ (∀ j > (N:ℤ), F j = ⊥)

structure Grid (E : ℕ → Submodule ℂ W) (e : W →ₗ[ℂ] ℂ) (N q : ℕ) (R : ℝ) where
  η₀ : ℝ
  η : ℝ
  positive : 0 < η₀
  lower : η₀ ≤ η
  upper : η ≤ 1
  value : (ℤ → Submodule ℂ W) → ℝ
  mono : ∀ F G, Valid N F → Valid N G → (∀ j, F j ≤ G j) → value F ≤ value G
  residue : BoundedFrames E (twoStep e) → ∀ F : ℤ → Submodule ℂ W,
    Antitone F → (∀ j ≤ -(N:ℤ), F j = ⊤) → (∀ j > (N:ℤ), F j = ⊥) →
    BoundedFrames E F → ∀ a b,
    (∀ᶠ n in atTop, graded {0,1} (E n) (twoStep e) = a ∧
      graded (Icc (-(N:ℤ)) (N:ℤ)) (E n) F = b) →
    value F = measuredSize R η q a b

variable {E : ℕ → Submodule ℂ W} {e : W →ₗ[ℂ] ℂ} {q : ℕ} {R : ℝ}

theorem lower_bound (f : Flag W) (ha : Antitone f.filtration)
    (hl : ∀ j ≤ -(f.depth:ℤ), f.filtration j = ⊤)
    (hu : ∀ j > (f.depth:ℤ), f.filtration j = ⊥)
    (cc : Continuous f.conjugation)
    (realE : ∀ n x, x ∈ E n → f.conjugation x ∈ E n)
    (hne : e ≠ 0) (he : ∀ n, E n ≤ LinearMap.ker e)
    (hq : ∀ n, finrank ℂ (W ⧸ E n) = q)
    {p : W →L[ℂ] W} (h : Tendsto (fun n => proj (E n)) atTop (𝓝 p))
    (d : Grid E e f.depth q R) :
    2 * R * (q:ℝ) + 2 * d.η₀ * ((q:ℝ)-1) ≤ d.value f.filtration := by
  letI := f.scalarMap_surjective
  let B := space p
  have hc : B ≤ B.comap f.conjugation := fun {x} hx => stable h _ cc realE x hx
  have he' := kernel h e he
  have hq' := codim h q hq
  obtain ⟨P,hP,hsmall,hanti,him⟩ := Adapted.lift f.filtration ha B f.depth hl
  let F := Adapted.shorten f.filtration P f.depth
  have ht := transverse h hP
  obtain ⟨hact,hpass⟩ := MovingKernel.both h hP e he f.filtration ha f.depth
  have hlow : ∀ j ≤ -(f.depth:ℤ), F j = ⊤ := by
    intro j hj
    simp [F,Adapted.shorten,hj]
  have hhigh : ∀ j > (f.depth:ℤ), F j = ⊥ := by
    intro j hj
    simp [F,Adapted.shorten,hu _ hj,show ¬ j ≤ -(f.depth:ℤ) by omega]
  have hres := d.residue hact F hanti hlow hhigh hpass
    (active B e) (dormant f.depth q B f.filtration) (by
      filter_upwards [ranks ht hP.disjoint] with n hn
      rw [active_graded, dormant_graded _ _ _ _ hanti hlow hhigh (hq n)]
      constructor
      · unfold active
        rw [quotient_twoStep_index _ hne _ (he n),quotient_twoStep_index _ hne _ he',
          hq, hq']
      · unfold dormant
        congr 1
        refine sum_congr rfl fun j hj => ?_
        have hj' := (mem_Icc.mp hj).1
        have hsub : F j ≤ P := by
          simp [F,Adapted.shorten,show ¬ j ≤ -(f.depth:ℤ) by omega]
        rw [hn _ hsub]
        unfold F
        rw [him j hj])
  have hs := size_lower_bound f.conjugation f.conjugation_involutive B hc e hne he'
    f.depth f.filtration f.opposed R d.η₀ d.η d.lower d.upper (d.value F)
    (by change finrank ℂ (W ⧸ B) = q at hq'; rw [hq']; exact hres)
  change finrank ℂ (W ⧸ B) = q at hq'
  rw [hq'] at hs
  exact hs.trans (d.mono _ _ ⟨hanti,hlow,hhigh⟩ ⟨ha,hl,hu⟩ hsmall)

end TateToHodge.ResidueGrid
