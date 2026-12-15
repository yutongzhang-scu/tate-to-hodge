import TateToHodge.ScalarReflection

/-! # Scalar extension of the kernel of a system of equations -/
namespace TateToHodge.Comparison
open TensorProduct

variable {K L V W : Type*} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- A coaction minus the trivial coaction defines invariants by its kernel.
Flatness gives the same kernel after extending scalars. -/
theorem kernel_baseChange (L : Type*) [Field L] [Algebra K L] (f : V →ₗ[K] W) :
    (LinearMap.ker f).baseChange L =
      LinearMap.ker (AlgebraTensorModule.lTensor L L f) := by
  have h : LinearMap.ker (AlgebraTensorModule.lTensor L L f) =
      LinearMap.range (AlgebraTensorModule.lTensor L L (LinearMap.ker f).subtype) := by
    rw [← LinearMap.exact_iff]
    exact Module.Flat.lTensor_exact L (LinearMap.exact_subtype_ker_map f)
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    change AlgebraTensorModule.lTensor L L f ((1 : L) ⊗ₜ[K] x) = 0
    simp [LinearMap.mem_ker.mp hx]
  · rw [h]
    rintro _ ⟨x, rfl⟩
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a x =>
      simp only [AlgebraTensorModule.lTensor_tmul]
      exact Submodule.tmul_mem_baseChange_of_mem a x.property
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

end TateToHodge.Comparison
