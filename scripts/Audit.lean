import TateToHodge
import Lean.Util.CollectAxioms

/-! Run after building the library. The dependency traversal is shared across
theorem declarations of the project's modules, including private declarations.
It does not establish the mathematical adequacy of explicit hypotheses. -/

open Lean in
run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  let mut count : Nat := 0
  let mut project : Array Name := #[]
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    if (`TateToHodge).isPrefixOf mod then
      count := count + 1
      project := project.push mod
      for decl in env.header.moduleData[i]!.constants do
        if let .axiomInfo info := decl then
          -- Lean creates unsafe code-generation stubs for specializations.
          unless info.isUnsafe do throwError "Project axiom {info.name}"
        if let .thmInfo info := decl then
          names := names.push info.name
  for file in ← System.FilePath.readDir "TateToHodge" do
    if file.path.extension == some "lean" then
      let mod := Name.str `TateToHodge (file.path.fileStem.getD "")
      unless project.contains mod do throwError "Unimported source {mod}"
  if decide (count < 2) || names.isEmpty then throwError "No project modules were checked"
  let (_, state) := ((names.forM CollectAxioms.collect).run env).run {}
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for a in state.axioms do
    unless allowed.contains a do
      throwError "Unexpected dependency {a}"
  logInfo m!"Checked {count} modules and {names.size} theorems (including generated theorems)."
  logInfo m!"Transitive axioms: {state.axioms}"
  -- Check that the main proofs actually use the intended reductions.
  -- Imported but unused modules do not enter this check.
  let routes : Array (Name × Array Name × Array Name) := #[
    (`TateToHodge.Manuscript.theorem11_surjective,
     #[`TateToHodge.Manuscript.theorem11,
       `TateToHodge.Manuscript.mainH,
       `TateToHodge.Manuscript.descend,
       `TateToHodge.Manuscript.MS,
       `TateToHodge.Manuscript.HLnumber,
       `TateToHodge.Geometry.Theory.MS,
       `TateToHodge.Geometry.Theory.HLnumber,
       `TateToHodge.Geometry.Theory.on_model,
       `TateToHodge.Geometry.Theory.pull_model,
       `TateToHodge.Etale.Comparison.tate_iff,
       `TateToHodge.Etale.Comparison.surjective_iff,
       `TateToHodge.Etale.Comparison.commute,
       `TateToHodge.Etale.Comparison.principal,
       `TateToHodge.Etale.Comparison.class_fixed,
       `TateToHodge.Etale.twist_mul,
       `TateToHodge.Etale.deck_mul,
       `TateToHodge.Etale.coeff_additive,
       `TateToHodge.Etale.mult_reduce,
       `TateToHodge.Geometry.Variety.kills_iff,
       `TateToHodge.Geometry.Variety.span_supported,
       `TateToHodge.Geometry.Theory.pull_class,
       `TateToHodge.DeRham.Cover.totalComplex,
       `TateToHodge.DeRham.Cover.horizontal_square,
       `TateToHodge.DeRham.Cover.vertical_square,
       `TateToHodge.DeRham.DoubleComplex.filtration,
       `TateToHodge.DeRham.Realization.F,
       `TateToHodge.Mon.prepare,
       `TateToHodge.Mon.Frame.admissible,
       `TateToHodge.Mon.Sequence.transitive,
       `TateToHodge.Mon.Comparison.presentation,
       `TateToHodge.Augment.Row.compatible,
       `TateToHodge.Augment.Hodge.opposite,
       `TateToHodge.GenericFrame.split_graph,
       `TateToHodge.GenericFrame.reciprocal_eval,
       `TateToHodge.GenericFrame.split_pull,
       `TateToHodge.Geometry.moving_systems,
       `TateToHodge.Geometry.constant_systems,
       `TateToHodge.Geometry.Relative.marked,
       `TateToHodge.Geometry.dual_test,
       `TateToHodge.Geometry.apply_cdk,
       `TateToHodge.Geometry.compactify,
       `TateToHodge.Lift.of_generalized_inverse,
       `TateToHodge.CDK.Pairs.forward,
       `TateToHodge.CDK.Pairs.backward,
       `TateToHodge.Mon.Geometric.pullback,
       `TateToHodge.ProjectedLocus.Piece.all_equations,
       `TateToHodge.WeightZero.FixedPart.components,
       `TateToHodge.WireComparison.Integral.quotient_kernel,
       `TateToHodge.IntegralKernel.lift,
       `TateToHodge.WireComparison.Plan.Push.factor,
       `TateToHodge.WireComparison.Plan.legal,
       `TateToHodge.WireComparison.Plan.original_reduces,
       `TateToHodge.WireComparison.Plan.original_small,
       `TateToHodge.WireComparison.preserves,
       `TateToHodge.Transfer.remove_denominator,
       `TateToHodge.ScalarReflection.tensorExtension_span_reflection,
       `TateToHodge.Continuation.Marking.continue_orbit,
       `TateToHodge.ArithmeticOrbit.Data.rank_one,
       `TateToHodge.ResidueGrid.lower_bound,
       `TateToHodge.ResidueGrid.active_graded,
       `TateToHodge.ResidueGrid.dormant_graded,
       `TateToHodge.ResidueGrid.summation,
       `TateToHodge.Difference.indexOn_eq_graded,
       `TateToHodge.PairCover.transport,
       `TateToHodge.Geometry.Family.lifted,
       `TateToHodge.GenericFrame.constant_coordinate,
       `TateToHodge.MarkedFlags.Presentation.inputs,
       `TateToHodge.ArithmeticOrbit.Data.estimate,
       `TateToHodge.ArithmeticOrbit.Data.sufficient,
       `TateToHodge.GenericFrame.twist_indices,
       `TateToHodge.GenericFrame.transverse,
       `TateToHodge.WeightZero.Mark.hodge,
       `TateToHodge.ProjectedLocus.Piece.Branch.germ,
       `TateToHodge.ProjectedLocus.Piece.Branch.center_hodge,
       `TateToHodge.WireComparison.Integral.select,
       `TateToHodge.WireComparison.Integral.generates,
       `TateToHodge.WireComparison.Integral.row_eq,
       `TateToHodge.WireComparison.Integral.rank,
       `TateToHodge.WireComparison.Integral.sat_iff,
       `TateToHodge.DyadicReduction.index,
       `TateToHodge.DyadicReduction.diagonal,
       `TateToHodge.DyadicReduction.project_onto,
       `TateToHodge.DyadicReduction.translate,
       `TateToHodge.Saturation.split,
       `TateToHodge.Saturation.full_rank,
       `TateToHodge.Saturation.stable_sat,
       `TateToHodge.RationalOrbit.codim,
       `TateToHodge.RationalOrbit.member,
       `TateToHodge.RationalOrbit.reflect,
       `TateToHodge.RationalOrbit.small_rows,
       `TateToHodge.ArithmeticOrbit.Data.fixes,
       `TateToHodge.ArithmeticOrbit.Data.le_ker,
       `TateToHodge.ArithmeticOrbit.Data.HLorbit,
       `TateToHodge.KernelHeight.annihilator,
       `TateToHodge.KernelHeight.eliminate,
       `TateToHodge.NumberPackets.mass_lifts,
       `TateToHodge.WireComparison.Plan.Sites.lifted,
       `TateToHodge.MovingKernel.both,
       `TateToHodge.MovingKernel.transport,
       `TateToHodge.MovingKernel.frames,
       `TateToHodge.FlagBasis.simultaneous,
       `TateToHodge.FlagBasis.joint,
       `TateToHodge.SliceDescent.descent,
       `TateToHodge.Geometry.Theory.betti_surjective_iff,
       `TateToHodge.Transfer.Constant.HLnumber,
       `TateToHodge.Monodromy.fixedOver_of_surjective,
       `TateToHodge.Transfer.spread,
       `TateToHodge.Lift.hodgeClassLift,
       `TateToHodge.Lift.finite_stabilizer_index,
       `TateToHodge.Lift.finite_orbit_of_integral_bounds,
       `TateToHodge.Geometry.Theory.extend_invariant,
       `TateToHodge.Geometry.Theory.integral_multiple,
       `TateToHodge.Geometry.Theory.surjective_iff,
       `TateToHodge.Geometry.Variety.pullbackBetti,
       `TateToHodge.Geometry.Variety.analyticTopology,
       `TateToHodge.Geometry.Variety.rationalEquivalence,
       `TateToHodge.Etale.Comparison.equivariant,
       `TateToHodge.Etale.Comparison.fixedEquiv,
       `TateToHodge.Etale.cohomology,
       `TateToHodge.Etale.twist,
       `TateToHodge.Etale.integral,
       `TateToHodge.Etale.HQ,
       `TateToHodge.DeRham.Rel.exterior,
       `TateToHodge.DeRham.Rel.alternate,
       `TateToHodge.DeRham.diff_symb,
       `TateToHodge.Mon.Sequence.returnData,
       `TateToHodge.Mon.Approximation,
       `TateToHodge.Mon.Eligible,
       `TateToHodge.Mon.Frame.indices,
       `TateToHodge.Mon.Sheet.open_image,
       `TateToHodge.Mon.Sheet.small,
       `TateToHodge.CDK.Pairs.flat_restriction,
       `TateToHodge.WireComparison.Plan.Comparison.measurements,
       `TateToHodge.WireComparison.Plan.Sites.Selection.lift,
       `TateToHodge.WireComparison.Plan.Sites.Selection.path,
       `TateToHodge.GridScale.between,
       `TateToHodge.AffineDescent.descend],
     #[`TateToHodge.CurvePackets.lineprop,
       `TateToHodge.MatrixOrbit.orbit,
       `TateToHodge.DyadicPencil.tests,
       `TateToHodge.Geometry.Theory.trace,
       `TateToHodge.PacketOrbit.Kernels,
       `TateToHodge.OrbitBounds.BandEstimates]),
    (`TateToHodge.Manuscript.theorem11_support,
     #[`TateToHodge.Manuscript.theorem11,
       `TateToHodge.Geometry.Theory.algebraic_le,
       `TateToHodge.Geometry.Variety.span_supported,
       `TateToHodge.Geometry.Variety.restrictOutside],
     #[]),
    (`TateToHodge.Manuscript.theorem11_cocycle,
     #[`TateToHodge.Manuscript.theorem11,
       `TateToHodge.DeRham.Realization.mem_iff,
       `TateToHodge.Geometry.Variety.rational_cycle_iff],
     #[]),
    (`TateToHodge.Manuscript.HLnumber,
     #[`TateToHodge.Geometry.constant_systems,
       `TateToHodge.ArithmeticOrbit.Data.rank_one],
     #[`TateToHodge.Geometry.Theory.Tate,
       `TateToHodge.Etale.Comparison.Tate,
       `TateToHodge.Geometry.moving_systems]),
    (`TateToHodge.Manuscript.MS,
     #[`TateToHodge.Geometry.moving_systems,
       `TateToHodge.Lift.hodgeClassLift],
     #[`TateToHodge.Geometry.Theory.Tate,
       `TateToHodge.Etale.Comparison.Tate,
       `TateToHodge.Geometry.constant_systems])]
  for (entry, required, forbidden) in routes do
    let (_, deps) := ((CollectAxioms.collect entry).run env).run {}
    for n in required do
      unless deps.visited.contains n do throwError "Missing dependency {entry} -> {n}"
    for n in forbidden do
      if deps.visited.contains n then throwError "Unexpected dependency {entry} -> {n}"
    logInfo m!"Checked dependency route for {entry}"

#print axioms TateToHodge.Manuscript.descend
#check TateToHodge.Manuscript.descend
#print axioms TateToHodge.Manuscript.theorem11
#check TateToHodge.Manuscript.theorem11
#print axioms TateToHodge.Manuscript.theorem11_surjective
#check TateToHodge.Manuscript.theorem11_surjective
#print axioms TateToHodge.Manuscript.theorem11_support
#check TateToHodge.Manuscript.theorem11_support
#print axioms TateToHodge.Manuscript.theorem11_cocycle
#check TateToHodge.Manuscript.theorem11_cocycle
#print axioms TateToHodge.Manuscript.HLnumber
#check TateToHodge.Manuscript.HLnumber
#print axioms TateToHodge.Manuscript.MS
#check TateToHodge.Manuscript.MS

#print TateToHodge.Mon.Arithmetic
#print TateToHodge.Mon.Comparison
#print TateToHodge.Mon.Systems
#print TateToHodge.Geometry.SpreadingOut
#print TateToHodge.Geometry.Variations
#print TateToHodge.Geometry.VariationTheorems
#print TateToHodge.Geometry.ConstantTheory
#print TateToHodge.Geometry.Semisimplicity
#print TateToHodge.Geometry.NumberFieldDescent
#print TateToHodge.CDK.SmoothLoci
#print TateToHodge.Geometry.Theory
#print TateToHodge.Etale.Classes
#print TateToHodge.Etale.Comparison
#print TateToHodge.Etale.Comparison.Tate
