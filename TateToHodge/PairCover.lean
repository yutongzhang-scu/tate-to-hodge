import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.LocallyConstant.Basic

/-! # Transporting the tautological class on a space of pairs

A connected complex algebraic component is path connected. Pull its
tautological class to the fiber product with the universal cover. In
the Betti trivialization this class is locally constant. The result
below constructs a lift and identifies its endpoint.
-/
namespace TateToHodge.PairCover
open Set
variable {A U X V : Type*} [TopologicalSpace A] [PathConnectedSpace A]
  [TopologicalSpace U] [TopologicalSpace X] {π : A → X} {p : U → X}

abbrev Fiber (π : A → X) (p : U → X) := {a : A × U // π a.1 = p a.2}

theorem transport (cont : Continuous π) (cov : IsCoveringMap p)
    (f : Fiber π p → V) (hf : IsLocallyConstant f)
    {a : A} {u : U} (h : π a = p u) (z : A) :
    ∃ (v : U) (hv : π z = p v), f ⟨(z,v),hv⟩ = f ⟨(a,u),h⟩ := by
  let γ := PathConnectedSpace.somePath a z
  let c : C(unitInterval,X) := ⟨π ∘ γ,cont.comp γ.continuous⟩
  obtain ⟨l,hl,h₀⟩ := cov.exists_path_lifts c u (by
    change π (γ 0) = p u
    rw [γ.source,h])
  have H (s : unitInterval) : π (γ s) = p (l s) := (congrFun hl s).symm
  let b : unitInterval → Fiber π p := fun s => ⟨(γ s,l s),H s⟩
  have hb : Continuous b := (γ.continuous.prodMk l.continuous).subtype_mk _
  have hend : π z = p (l 1) := γ.target ▸ H 1
  have h₁ : b 1 = ⟨(z,l 1),hend⟩ := Subtype.ext (Prod.ext γ.target rfl)
  have h₂ : b 0 = ⟨(a,u),h⟩ := Subtype.ext (Prod.ext γ.source h₀)
  have eq := (hf.comp_continuous hb).apply_eq_of_preconnectedSpace 1 0
  refine ⟨l 1,hend,?_⟩
  simpa only [Function.comp_apply,h₁,h₂] using eq

end TateToHodge.PairCover
