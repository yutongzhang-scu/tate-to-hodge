import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # The Betti spaces for the geometric lift

This interface is used only for the argument on the universal cover
and the invariant-cycle lift. The application in CycleRealization fixes
its objects to smooth projective schemes and singular cohomology.
-/
universe u v w r s

namespace TateToHodge

/-- A bundled rational vector space used for rational Hodge classes. -/
structure RationalSpace where
  carrier : Type u
  addCommGroup : AddCommGroup carrier
  module : Module ℚ carrier

instance (V : RationalSpace) : AddCommGroup V.carrier := V.addCommGroup
instance (V : RationalSpace) : Module ℚ V.carrier := V.module

structure Framework where
  complexVariety : Type v
  numberFieldModel : complexVariety → Type w
  hodgeSpace : complexVariety → RationalSpace.{r}
  bettiSpace : complexVariety → RationalSpace.{s}
  toBetti : ∀ X, (hodgeSpace X).carrier →ₗ[ℚ] (bettiSpace X).carrier
  toBetti_injective : ∀ X, Function.Injective (toBetti X)
  morphism : complexVariety → complexVariety → Type u
  pullbackBetti : ∀ {X Y}, morphism X Y → (bettiSpace Y).carrier →ₗ[ℚ] (bettiSpace X).carrier

/-- The output of the geometric argument in Corollary 4.2. -/
def HodgeClassLift (F : Framework) : Prop :=
  ∀ (X : F.complexVariety) (v : (F.hodgeSpace X).carrier),
    ∃ (Y : F.complexVariety) (_M : F.numberFieldModel Y)
      (i : F.morphism X Y) (w : (F.hodgeSpace Y).carrier),
      F.pullbackBetti i (F.toBetti Y w) = F.toBetti X v

end TateToHodge
