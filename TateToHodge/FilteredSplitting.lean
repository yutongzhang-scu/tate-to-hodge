import TateToHodge.CycleRealization

/-! # Filtered splittings give compatible complements

For a morphism of polarizable rational Hodge structures we use the
semisimplicity theorem as the existence of a filtered generalized inverse.
The construction below gives the two rational complements needed for
the lifting argument. It is independent of the class being lifted.
-/
noncomputable section
namespace TateToHodge.Lift
variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

theorem retr (P : Submodule ℚ V) :
    ∃ a : V →ₗ[ℚ] V, (∀ x, a x ∈ P) ∧ ∀ x ∈ P, a x = x := by
  obtain ⟨R,hR⟩ := Submodule.exists_isCompl P
  let p := P.linearProjOfIsCompl R hR
  exact ⟨P.subtype.comp p,fun x => (p x).property,
    fun x hx => by
      change (↑(p x) : V) = x
      exact congrArg Subtype.val
        (show p (⟨x,hx⟩ : P) = ⟨x,hx⟩ from Submodule.linearProjOfIsCompl_apply_left hR _)⟩

theorem ker_compl (P : Submodule ℚ V) (a : V →ₗ[ℚ] V)
    (im : ∀ x, a x ∈ P) (fix : ∀ x ∈ P, a x = x) : IsCompl P (LinearMap.ker a) := by
  constructor
  · exact Submodule.disjoint_def.mpr fun x hx h =>
      (fix _ hx).symm.trans (LinearMap.mem_ker.mp h)
  · apply codisjoint_iff.mpr
    apply top_unique
    intro x _
    exact Submodule.mem_sup.mpr ⟨a x,im _,x - a x,
      LinearMap.mem_ker.mpr (by rw [map_sub,fix _ (im _),sub_self]),add_sub_cancel _ _⟩

theorem of_generalized_inverse (P : Submodule ℚ V) (Q : Submodule ℚ W)
    (f : V →ₗ[ℚ] W) (s : W →ₗ[ℚ] V)
    (hf : ∀ x ∈ P, f x ∈ Q) (hs : ∀ y ∈ Q, s y ∈ P)
    (inv : ∀ x, f (s (f x)) = f x) :
    Nonempty (CompatibleComplements P.subtype Q.subtype f) := by
  obtain ⟨a,ha,ea⟩ := retr P
  obtain ⟨b,hb,eb⟩ := retr Q
  let j : V →ₗ[ℚ] V := LinearMap.id - s.comp f
  let k : W →ₗ[ℚ] W := LinearMap.id - f.comp s
  let p := (j.comp a).comp j + (s.comp b).comp f
  let q := (k.comp b).comp k + ((f.comp s).comp b).comp (f.comp s)
  have ha' (x) : p x ∈ P := P.add_mem
    (P.sub_mem (ha _) (hs _ (hf _ (ha _)))) (hs _ (hb _))
  have hb' (y) : q y ∈ Q := Q.add_mem
    (Q.sub_mem (hb _) (hf _ (hs _ (hb _)))) (hf _ (hs _ (hb _)))
  have ea' (x) (hx : x ∈ P) : p x = x := by
    have hj : j x ∈ P := P.sub_mem hx (hs _ (hf _ hx))
    change j (a (j x)) + s (b (f x)) = x
    rw [ea _ hj,eb _ (hf _ hx)]
    simp [j,inv]
  have eb' (x) (hx : x ∈ Q) : q x = x := by
    have hk : k x ∈ Q := Q.sub_mem hx (hf _ (hs _ hx))
    change k (b (k x)) + f (s (b (f (s x)))) = x
    rw [eb _ hk,eb _ (hf _ (hs _ hx))]
    simp [k,inv]
  have comm (x) : q (f x) = f (p x) := by
    change k (b (k (f x))) + f (s (b (f (s (f x))))) =
      f (j (a (j x)) + s (b (f x)))
    have hk : k (f x) = 0 := by simp [k,inv]
    have hj (z) : f (j z) = 0 := by simp [j,inv]
    rw [hk,map_zero,map_zero,zero_add,inv,map_add,hj,zero_add]
  refine ⟨⟨LinearMap.ker p,LinearMap.ker q,?_,?_,?_,?_⟩⟩
  · rw [Submodule.range_subtype]; exact ker_compl P p ha' ea'
  · rw [Submodule.range_subtype]; exact ker_compl Q q hb' eb'
  · rw [Submodule.range_subtype]; exact fun x => hf _ x.property
  · intro x hx
    exact LinearMap.mem_ker.mpr (by rw [comm,LinearMap.mem_ker.mp hx,map_zero])

end TateToHodge.Lift

namespace TateToHodge.Geometry
open TensorProduct
variable {p : ℕ} {X Y : Variety ℂ} (t : Theory p)

def Filtered (f : B p X →ₗ[ℚ] B p Y) : Prop :=
  ∀ j, (t.F X j).map (f.baseChange ℂ) ≤ t.F Y j

theorem Filtered.preserves {f : B p X →ₗ[ℚ] B p Y} (hf : Filtered t f) :
    ∀ x ∈ t.hodge X, f x ∈ t.hodge Y := by
  intro x hx
  exact hf p ⟨(1:ℂ) ⊗ₜ[ℚ] x,hx,by rw [LinearMap.baseChange_tmul]; rfl⟩

/-- Functoriality and semisimplicity on the whole filtration, for any
morphism between smooth projective complex varieties. -/
structure Semisimplicity : Prop where
  morphism : ∀ {X Y : Variety ℂ} (i : X.hom Y), Filtered t (Variety.pullbackBetti (2*p) i)
  split : ∀ {X Y : Variety ℂ} (f : B p X →ₗ[ℚ] B p Y), Filtered t f →
    ∃ g : B p Y →ₗ[ℚ] B p X, Filtered t g ∧ ∀ x, f (g (f x)) = f x

def Semisimplicity.complements (h : Semisimplicity t) (i : X.hom Y) :
    Lift.CompatibleComplements (t.hodge Y).subtype (t.hodge X).subtype
      (Variety.pullbackBetti (2*p) i) := by
  apply Classical.choice
  have hf := h.morphism i
  obtain ⟨g,hg,he⟩ := h.split _ hf
  exact Lift.of_generalized_inverse _ _ _ g (Filtered.preserves t hf) (Filtered.preserves t hg) he

end TateToHodge.Geometry
