import TateToHodge.Continuation
import TateToHodge.RationalOrbit

/-! # Reducing the integral points of a rational annihilator

The lattice of integral rows inside a rational subspace is primitive.
An element modulo a power of two annihilating those rows lifts to a
single integral vector in the complex annihilator, by subtracting a
functional composed with the integral retraction.
-/
noncomputable section
namespace TateToHodge.IntegralKernel
open Module Submodule RationalOrbit WireRows
variable {r m : ℕ} (D : Submodule ℚ (Row r ℚ))

abbrev Z (r : ℕ) := Fin r → ℤ

def integers : Z r →ₗ[ℤ] Row r ℚ where
  toFun z i := z i
  map_add' a b := funext fun i => Int.cast_add _ _
  map_smul' a y := by ext i; simp

def rows := (D.restrictScalars ℤ).comap integers

theorem primitive : Saturation.sat (rows D) = rows D := by
  refine le_antisymm ?_ (Saturation.le _)
  rintro z ⟨c,hc,hz⟩
  have h : (c:ℚ) ≠ 0 := by exact_mod_cast hc
  change integers (c • z) ∈ D at hz
  rw [map_smul,← Int.cast_smul_eq_zsmul ℚ] at hz
  exact (D.smul_mem_iff h).mp hz

theorem retraction :
    ∃ p : Z r →ₗ[ℤ] Z r, (∀ x, p x ∈ rows D) ∧ (∀ x ∈ rows D, p x = x) := by
  have he := Saturation.split (rows D)
  rw [primitive] at he
  obtain ⟨p,hp⟩ := he
  exact ⟨(rows D).subtype.comp p,fun x => (p x).property,
    fun x hx => congrArg Subtype.val (hp ⟨x,hx⟩)⟩

variable {K : Type} [Field K] [Algebra ℚ K]

def form (K : Type) [CommRing K] (w : Z r) : Dual K (Row r K) where
  toFun z := ∑ i, (w i : K) * z i
  map_add' z y := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' a y := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem form_equation (w : Z r) (x : Row r ℚ) :
    form K w (extend K x) = algebraMap ℚ K (form ℚ w x) := by
  change (∑ i, (w i : K) * algebraMap ℚ K (x i)) =
    algebraMap ℚ K (∑ i, (w i : ℚ) * x i)
  simp only [map_sum,map_mul,map_intCast]

theorem form_integers (w z : Z r) :
    form ℚ w (integers z) = (form ℤ w z : ℚ) := by
  simp [form,integers]

theorem orthogonal (K : Type) [Field K] [Algebra ℚ K] (w : Z r) :
    over K D ≤ LinearMap.ker (form K w) ↔ D ≤ LinearMap.ker (form ℚ w) := by
  rw [over,span_le]
  constructor
  · intro h x hx
    have he := LinearMap.mem_ker.mp (h (Set.mem_image_of_mem (extend K) hx))
    rw [form_equation] at he
    exact (map_eq_zero_iff _ (algebraMap ℚ K).injective).mp he
  · rintro h y ⟨x,hx,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,form_equation,LinearMap.mem_ker.mp (h hx),map_zero]

theorem clears (w : Z r) (h : ∀ z ∈ rows D, form ℤ w z = 0) :
    D ≤ LinearMap.ker (form ℚ w) := by
  intro x hx
  obtain ⟨N,hN,hz⟩ := Continuation.denominators x
  choose z eq using hz
  have he : (N:ℚ) • x = integers z := funext eq
  have hm : z ∈ rows D := by
    change integers z ∈ D
    rw [← he]
    exact D.smul_mem _ hx
  have hn : (N:ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  exact ((LinearMap.ker (form ℚ w)).smul_mem_iff hn).mp
    (by rw [he,LinearMap.mem_ker,form_integers,h _ hm,Int.cast_zero])

variable {W : Type} [AddCommGroup W] [Module ℂ W] (b : Basis (Fin r) ℂ W)

def vector (w : Z r) := ∑ i, (w i : ℂ) • b i

theorem betti_test (w : Z r) :
    vector b w ∈ (betti D b).dualCoannihilator ↔ D ≤ LinearMap.ker (form ℚ w) := by
  rw [← orthogonal D ℂ w,Submodule.mem_dualCoannihilator]
  have he (y : Row r ℂ) : b.constr ℂ y (vector b w) = form ℂ w y := by
    simp [vector,form,Basis.constr_basis]
  constructor
  · intro h y hy
    exact (he y).symm.trans (h _ ⟨y,hy,rfl⟩)
  · rintro h _ ⟨y,hy,rfl⟩
    exact (he y).trans (LinearMap.mem_ker.mp (h hy))

def reduce (m : ℕ) (z : Z r) : Wire r m := fun i => (z i : ZMod (2^m))

theorem lift (x : Wire r m) (h : ∀ z ∈ rows D, ∑ i, x i * (z i : ZMod (2^m)) = 0) :
    ∃ w : Z r, vector b w ∈ (betti D b).dualCoannihilator ∧ reduce m w = x := by
  let a : Z r := fun j => ((x j).val : ℤ)
  have he : ∀ i, (a i : ZMod (2^m)) = x i := by
    intro i
    simp only [a,Int.cast_natCast,ZMod.natCast_zmod_val]
  have ha (z : Z r) (hz : z ∈ rows D) : (form ℤ a z : ZMod (2^m)) = 0 := by
    simp [form,he,h z hz]
  obtain ⟨p,hp,eq⟩ := retraction D
  let g : Dual ℤ (Z r) := form ℤ a - (form ℤ a).comp p
  let c := Pi.basisFun ℤ (Fin r)
  let w : Z r := fun i => g (c i)
  have eval (f : Z r) (j) : form ℤ f (c j) = f j := by
    simp [form,c,Pi.single_apply]
  have eg : form ℤ w = g := c.ext (fun i => eval w i)
  refine ⟨w,(betti_test D b w).mpr (clears D w ?_),?_⟩
  · intro z hz
    rw [eg]
    change form ℤ a z - form ℤ a (p z) = 0
    rw [eq z hz,sub_self]
  · funext i
    change ((form ℤ a (c i) - form ℤ a (p (c i)) : ℤ) : ZMod (2^m)) = _
    rw [Int.cast_sub,eval,ha _ (hp _),sub_zero,he]

end TateToHodge.IntegralKernel
