import Orlicz

/-!
Run `lake build` and then `lake env lean Verify.lean` in the project directory.
The audit covers every declaration from the modules in `Orlicz`, including
private declarations. The dependency checks below are separate from the axiom audit.
-/

open Lean

private def sourceModules : IO NameSet := do
  let mut modules : NameSet := {}
  unless ← System.FilePath.pathExists "Orlicz.lean" do
    throw <| IO.userError "Run Verify.lean in the project directory."
  modules := modules.insert `Orlicz
  for path in (← System.FilePath.walkDir "Orlicz") do
    if path.extension == some "lean" then
      let stem := String.intercalate "." (path.withExtension "").components
      modules := modules.insert stem.toName
  return modules

private def isProjectModule (m : Name) : Bool :=
  (`Orlicz).isPrefixOf m

private def inProject (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some i => isProjectModule env.header.moduleNames[i.toNat]!

private def standardAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

/- Lean generates runtime implementations for recursive definitions and for
   constructor indices. The audit checks their axiom dependencies too. -/
private def isRuntimeImpl (env : Environment) (ci : ConstantInfo) : Bool := Id.run do
  let .defnInfo d := ci | return false
  if let some p := Compiler.isUnsafeRecName? d.name then
    let some original := env.find? p | return false
    return ci.isPartial && !original.isUnsafe && !original.isPartial
  let .str p "_impl" := d.name | return false
  return ci.isUnsafe && (isCtorIdxCore? env p).isSome && Compiler.getImplementedBy? env p == some d.name &&
    d.value.getUsedConstants.contains `getObjTagNat

run_cmd do
  let env ← getEnv
  let sources ← sourceModules
  let mut decls : Nat := 0
  let mut thms : Nat := 0
  let mut modules : Nat := 0
  let mut used : NameSet := {}
  for m in env.header.moduleNames do
    unless isProjectModule m do continue
    unless sources.contains m do throwError "Imported module {m} has no source"
    let some i := env.getModuleIdx? m | throwError "Missing module {m}"
    modules := modules + 1
    for ci in env.header.moduleData[i.toNat]!.constants do
      let n := ci.name
      if let .axiomInfo _ := ci then throwError "Project axiom {n}"
      if ci.isUnsafe || ci.isPartial then
        unless isRuntimeImpl env ci do throwError "Unsafe or partial declaration {n}"
        logInfo m!"Lean generated the runtime implementation {n}."
      if ci.type.hasSorry || (ci.value? true).any Expr.hasSorry then
        throwError "Incomplete declaration {n}"
      for ax in (← collectAxioms n) do
        unless standardAxioms.contains ax do throwError "Unexpected axiom {ax} in {n}"
        used := used.insert ax
      decls := decls + 1
      if ci.isTheorem then thms := thms + 1
  unless thms > 0 do throwError "No theorems found"
  logInfo m!"Checked {decls} declarations, including {thms} theorems, in {modules} modules."
  logInfo m!"Axioms used by the library: {used.toList}"
  for m in sources do
    unless (env.getModuleIdx? m).isSome do logError m!"Source module {m} was not imported"

/- Trace bodies separately. A theorem mentioned only in the type of another
declaration does not count as a proof of an intermediate step. -/
private partial def proofTerms (env : Environment) (n : Name)
    (seen : NameSet := {}) : NameSet := Id.run do
  if seen.contains n then return seen
  if !inProject env n then return seen.insert n
  let some ci := env.find? n | return seen
  let mut result := seen.insert n
  if let some term := ci.value? true then
    for d in term.getUsedConstants do
      result := proofTerms env d result
  return result

private def proofPaths : List (Name × List Name) := [
  (`Orlicz.theorem_2_1, [
    `Orlicz.lemma_3_3,
    `Orlicz.EvenHypotheses.bound,
    `Orlicz.cases_ab,
    `Orlicz.case_c,
    `Orlicz.case_d,
    `Orlicz.Polar.volume_product,
    `Orlicz.Polar.small_strip,
    `Orlicz.box,
    `Orlicz.Path.normalized_control,
    `Orlicz.Path.lemma_3_2,
    `Orlicz.eq_3_3,
    `Orlicz.eq_3_4,
    `Orlicz.volume_derivative,
    `Orlicz.entropy_derivative_smooth,
    `Orlicz.Path.normalized_limit,
    `Orlicz.Path.subconvergence,
    `Orlicz.lemma_3_2_equality,
    `Orlicz.Regularity.lemma_3_1,
    `Orlicz.Regularity.lemma_3_4,
    `Orlicz.Regularity.lemma_3_5,
    `Orlicz.Regularity.lemma_3_6,
    `Orlicz.Regularity.curvature_contact,
    `Orlicz.Regularity.Frame.maximum,
    `Orlicz.Regularity.Frame.minimum,
    `Orlicz.principal_identities,
    `Orlicz.Path.Evolution.invariant,
    `Orlicz.Nonlocal.existence,
    `Orlicz.Nonlocal.short,
    `Orlicz.Nonlocal.higher,
    `Orlicz.Nonlocal.Maximal.continuation,
    `Orlicz.Nonlocal.unique,
    `Orlicz.Path.unweighted,
    `Orlicz.unweighted_zero]),
  (`Orlicz.theorem_2_3_counterexample, [
    `Orlicz.Counter.construction,
    `Orlicz.Counter.Time.time_maps,
    `Orlicz.Counter.Time.shoot,
    `Orlicz.Counter.solution,
    `Orlicz.Counter.Example.prescribed,
    `Orlicz.Counter.Example.no_gradient_inequality,
    `Orlicz.Counter.Example.all_limits,
    `Orlicz.Counter.same_support,
    `Orlicz.Counter.geometric_scalar,
    `Orlicz.Counter.LimitArc.no_pointwise,
    `Orlicz.Counter.large,
    `Orlicz.Counter.small,
    `Orlicz.Counter.separated,
    `Orlicz.Counter.speed_smooth,
    `Orlicz.Counter.f_smooth,
    `Orlicz.Counter.f_pos]),
  (`Orlicz.Counter.Time.time_maps, [
    `Orlicz.Counter.Time.contracting_plan,
    `Orlicz.Counter.Time.Spectrum.contract_time,
    `Orlicz.Counter.Time.Spectrum.energy_decay,
    `Orlicz.Counter.Time.Spectrum.energy,
    `Orlicz.Counter.Time.Spectrum.decay,
    `Orlicz.Counter.Time.Chart.implicit_exists,
    `Orlicz.Counter.Time.zones,
    `Orlicz.Counter.Time.tube_uniform,
    `Orlicz.Counter.Time.Zone.ready,
    `Orlicz.Counter.Time.Evaluation.estimate,
    `Orlicz.Counter.Time.project_force,
    `Orlicz.Counter.Time.tangent_evolution,
    `Orlicz.Counter.Time.ready_map,
    `Orlicz.Counter.Time.continuous_advance,
    `Orlicz.Counter.Time.Ready.estimate,
    `Orlicz.Counter.Time.Ready.evolution,
    `Orlicz.Counter.Time.segment,
    `Orlicz.Counter.Time.continuous_result,
    `Orlicz.Counter.Time.Available.solved,
    `Orlicz.Counter.Time.scales,
    `Orlicz.Counter.Time.endpoint_linear,
    `Orlicz.Counter.Time.eigen_solution]),
  (`Orlicz.Counter.Time.shoot, [
    `Orlicz.Counter.prescribe_motion,
    `Orlicz.Counter.kernels,
    `Orlicz.Counter.row_extends,
    `Orlicz.Counter.Vol.system,
    `Orlicz.Counter.Vol.solve,
    `Orlicz.Counter.Vol.Solution.derivative_bound,
    `Orlicz.Counter.Vol.build,
    `Orlicz.Counter.Vol.active,
    `Orlicz.Counter.Time.Chart.projection_variation,
    `Orlicz.Counter.passage,
    `Orlicz.Counter.angular_step,
    `Orlicz.Counter.beta_step,
    `Orlicz.Counter.representation,
    `Orlicz.Counter.chart_exists,
    `Orlicz.Counter.Chart.entry_representation,
    `Orlicz.Counter.determinant_formula,
    `Orlicz.Counter.Vol.Estimates.transverse,
    `Orlicz.Counter.Vol.leading_nonneg]),
  (`Orlicz.Counter.solution, [
    `Orlicz.Counter.ReturnMap.orbit,
    `Orlicz.Counter.Shooting.select,
    `Orlicz.Counter.Shooting.hit,
    `Orlicz.Counter.miranda,
    `Orlicz.Counter.Time.initial_surface,
    `Orlicz.Counter.Time.orbit_tracks,
    `Orlicz.Counter.Time.compare,
    `Orlicz.Counter.Tracks.arc,
    `Orlicz.Counter.Tracks.reaches,
    `Orlicz.Counter.Tracks.only,
    `Orlicz.Counter.Tracks.visit,
    `Orlicz.Counter.RadialSteps.limit,
    `Orlicz.Counter.RadialSteps.log_step,
    `Orlicz.Counter.RadialSteps.angles,
    `Orlicz.Counter.Tracks.no_limit,
    `Orlicz.Counter.arc_injective,
    `Orlicz.local_flow,
    `Orlicz.Path.geometric_flow,
    `Orlicz.Path.Motion.continue_flow]),
  (`Orlicz.theorem_2_3_full_convergence_false, [
    `Orlicz.theorem_2_3_counterexample,
    `Orlicz.Counter.Example.prescribed,
    `Orlicz.Counter.Time.time_maps,
    `Orlicz.Counter.Tracks.no_limit]),
  (`Orlicz.theorem_2_3_limit_set, [
    `Orlicz.theorem_2_3_counterexample,
    `Orlicz.Counter.arc_formula,
    `Orlicz.Counter.LimitArc.no_pointwise,
    `Orlicz.Counter.Tracks.only,
    `Orlicz.Counter.Tracks.reaches,
    `Orlicz.Counter.geometric_scalar,
    `Orlicz.Counter.Time.time_maps]),
  (`Orlicz.theorem_2_3_subsequence, [
    `Orlicz.SeparatedLimits.separation,
    `Orlicz.Path.local_cluster,
    `Orlicz.Path.Motion.local_control,
    `Orlicz.Path.lemma_3_2_local,
    `Orlicz.volume_derivative,
    `Orlicz.entropy_derivative_smooth,
    `Orlicz.eq_3_5,
    `Orlicz.Path.subconvergence,
    `Orlicz.small_derivative,
    `Orlicz.Path.unweighted,
    `Orlicz.unweighted_zero,
    `Orlicz.Regularity.lemma_3_6,
    `Orlicz.principal_identities,
    `Orlicz.Scalar.local_existence,
    `Orlicz.Scalar.Maximal.long_time,
    `Orlicz.Scalar.precompact,
    `Orlicz.Scalar.Maximal.smooth,
    `Orlicz.Scalar.smoothTime]),
  (`Orlicz.theorem_2_3, [
    `Orlicz.theorem_2_3_subsequence,
    `Orlicz.Path.full_limit,
    `Orlicz.Path.angle,
    `Orlicz.Path.norm_control,
    `Orlicz.Path.local_gradient,
    `Orlicz.Path.close_on_tail,
    `Orlicz.first_exit,
    `Orlicz.length_interval,
    `Orlicz.length_estimate,
    `Orlicz.Path.test_deriv,
    `Orlicz.Path.pairing_bound,
    `Orlicz.Path.test_ext,
    `Orlicz.Path.smooth_of_tests]),
  (`Orlicz.proposition_4_6, [
    `Orlicz.Approx.radius_bound,
    `Orlicz.Approx.lemma44,
    `Orlicz.Approx.eq411,
    `Orlicz.Approx.lemma45_fixed,
    `Orlicz.Path.perturbed_barrier,
    `Orlicz.Path.Motion.lower,
    `Orlicz.Path.lemma_3_2,
    `Orlicz.Path.normalized_limit,
    `Orlicz.Regularity.lemma_3_6]),
  (`Orlicz.theorem_2_7, [
    `Orlicz.Approx.Assumption.approximation,
    `Orlicz.Approx.minGauge_eventually,
    `Orlicz.smooth_general,
    `Orlicz.Approx.smooth_approximation,
    `Orlicz.Approx.invariant_mollified_weak,
    `Orlicz.Approx.discrete_mollified_weak,
    `Orlicz.Approx.discrete_weak,
    `Orlicz.Approx.approximation_invariant,
    `Orlicz.Approx.eq412,
    `Orlicz.proposition_4_6,
    `Orlicz.corollary_4_7,
    `Orlicz.Approx.lemma43_inv,
    `Orlicz.measure_passage,
    `Orlicz.selection,
    `Orlicz.speed_passage,
    `Orlicz.weak_limit,
    `Orlicz.family_positive]),
  (`Orlicz.theorem_2_6, [
    `Orlicz.Approx.Law.approximation,
    `Orlicz.Approx.minGauge_eventually,
    `Orlicz.smooth_even,
    `Orlicz.even_sphere,
    `Orlicz.moments_even,
    `Orlicz.Approx.smooth_approximation,
    `Orlicz.Approx.discrete_weak,
    `Orlicz.Approx.eq412,
    `Orlicz.Path.normalized_limit,
    `Orlicz.measure_passage,
    `Orlicz.speed_passage,
    `Orlicz.weak_limit,
    `Orlicz.WeakSolution.weighted]),
  (`Orlicz.Christoffel.theorem_5_1, [
    `Orlicz.Christoffel.speed_exists,
    `Orlicz.Christoffel.initial_sphere,
    `Orlicz.Christoffel.support_bounds,
    `Orlicz.Christoffel.eq_5_3,
    `Orlicz.Christoffel.lower_quotient,
    `Orlicz.Christoffel.upper_quotient,
    `Orlicz.Christoffel.function_bounds,
    `Orlicz.Christoffel.largest_radius,
    `Orlicz.Christoffel.InverseForm.at_maximum,
    `Orlicz.Christoffel.InverseForm.inverse_bound,
    `Orlicz.Christoffel.curvature_control,
    `Orlicz.Christoffel.PolarFlow.concave,
    `Orlicz.Christoffel.PolarFlow.estimates,
    `Orlicz.Christoffel.PolarFlow.long_time,
    `Orlicz.Christoffel.positive_speed,
    `Orlicz.Christoffel.step_seven,
    `Orlicz.Christoffel.PolarFlow.steady,
    `Orlicz.Christoffel.surface]),
  (`Orlicz.Scalar.local_existence, [
    `Orlicz.Scalar.operator_exists,
    `Orlicz.Scalar.maximal,
    `Orlicz.Scalar.Slab.consistent,
    `Orlicz.Scalar.model,
    `Orlicz.Scalar.Slab.deriv]),
  (`Orlicz.Scalar.Maximal.long_time, [
    `Orlicz.Scalar.Maximal.control,
    `Orlicz.Scalar.global,
    `Orlicz.Scalar.polarEstimates,
    `Orlicz.Scalar.polarConcave,
    `Orlicz.Scalar.primal_flow]),
  (`Orlicz.gradient_obstruction, [
    `Orlicz.Flat.smooth,
    `Orlicz.Flat.separation,
    `Orlicz.Flat.failure,
    `Orlicz.Flat.gap,
    `Orlicz.Flat.gradient,
    `Orlicz.Flat.obstruction,
    `Orlicz.Flat.smooth_limit,
    `Orlicz.Flat.stationary,
    `Orlicz.Flat.failure_at_sphere]),
  (`Orlicz.theorem_2_1_geometric, [
    `Orlicz.theorem_2_1,
    `Orlicz.InitialEmbedding.lift,
    `Orlicz.Path.geometric_flow_initial,
    `Orlicz.Path.lift_labels,
    `Orlicz.Lift.trajectories,
    `Orlicz.Lift.Extension.velocity,
    `Orlicz.Lift.Extension.cancel]),
  (`Orlicz.theorem_2_3_geometric_of_gradient, [
    `Orlicz.theorem_2_3,
    `Orlicz.Path.geometric_flow_initial,
    `Orlicz.Path.full_limit]),
  (`Orlicz.theorem_2_3_geometric_subsequence, [
    `Orlicz.theorem_2_3_subsequence,
    `Orlicz.Path.geometric_flow_initial]),
  (`Orlicz.remark_2_4_subsequence, [
    `Orlicz.remark_2_4,
    `Orlicz.theorem_2_3_geometric_subsequence]),
  (`Orlicz.principal_identities, [
    `Orlicz.Path.SmoothTime.sσ,
    `Orlicz.Path.frame_sR,
    `Orlicz.Path.SmoothTime.sW,
    `Orlicz.Path.SmoothTime.sv,
    `Orlicz.Path.frame_radiusTime,
    `Orlicz.Path.frame_radiusGrad,
    `Orlicz.Path.SmoothTime.detTime,
    `Orlicz.Path.A_codazzi,
    `Orlicz.Path.frame_radiusHess,
    `Orlicz.Path.detGrad,
    `Orlicz.Path.detHess,
    `Orlicz.Path.SmoothTime.normTime,
    `Orlicz.Path.normGrad,
    `Orlicz.Path.normHess]),
  (`Orlicz.Nonlocal.short, [
    `Orlicz.Nonlocal.short_time,
    `Orlicz.Nonlocal.coefficient_fixed_point,
    `Orlicz.Nonlocal.Forced.slab,
    `Orlicz.Nonlocal.response_ratio,
    `Orlicz.Nonlocal.multiplier_bounds,
    `Orlicz.Forced.local_solvability,
    `Orlicz.Forced.operator_exists,
    `Orlicz.Forced.common_time,
    `Orlicz.Forced.uniform_problem,
    `Orlicz.Forced.time_small,
    `Orlicz.Forced.initial_small,
    `Orlicz.Forced.Seed.evolution,
    `Orlicz.Forced.Lift.spatial_regular,
    `Orlicz.Forced.Lift.smooth_orbit,
    `Orlicz.Forced.Lift.rescale]),
  (`Orlicz.Nonlocal.existence, [
    `Orlicz.Nonlocal.short,
    `Orlicz.Nonlocal.unique,
    `Orlicz.Nonlocal.Slab.compare,
    `Orlicz.Nonlocal.Slab.entropy_eq,
    `Orlicz.Nonlocal.maximal,
    `Orlicz.Nonlocal.Maximal.continuation,
    `Orlicz.Nonlocal.Maximal.global,
    `Orlicz.Nonlocal.Slab.paste,
    `Orlicz.Nonlocal.smooth_subseq,
    `Orlicz.Nonlocal.higher]),
  (`Orlicz.Nonlocal.higher, [
    `Orlicz.Nonlocal.polar_higher,
    `Orlicz.Nonlocal.polar_compact,
    `Orlicz.Nonlocal.polar_derivative,
    `Orlicz.Nonlocal.parameter,
    `Orlicz.Nonlocal.lipschitz,
    `Orlicz.Scalar.dual_jets,
    `ParabolicCurvature.Analysis.EK.perturbed_later,
    `ChristoffelMinkowski.SpatialSchauder.parameter_estimates,
    `TauCeti.PDE.param_positiveTime_holder]),
  (`Orlicz.theorem_2_6_even, [
    `Orlicz.theorem_2_6_measure,
    `Orlicz.theorem_2_6,
    `Orlicz.fullSpan_iff_support,
    `Orlicz.Weighted.measure_eq,
    `Orlicz.body_image]),
  (`Orlicz.theorem_2_7_group, [
    `Orlicz.theorem_2_7_measure,
    `Orlicz.theorem_2_7,
    `Orlicz.spanning_iff_support,
    `Orlicz.WeakSolution.extended_measure_eq,
    `Orlicz.zeroExtension_assumption,
    `Orlicz.body_image]),
  (`Orlicz.Christoffel.theorem_5_1_flow, [
    `Orlicz.Christoffel.Motion.parametrized,
    `Orlicz.Christoffel.Motion.Family.velocity,
    `Orlicz.Christoffel.Motion.Family.cancel,
    `Orlicz.Christoffel.PolarFlow.steady_with_limit,
    `Orlicz.Christoffel.PolarFlow.primal_limit,
    `Orlicz.Christoffel.PolarFlow.long_time,
    `Orlicz.Christoffel.curvature_control,
    `Orlicz.Christoffel.surface_with_support]),
  (`Orlicz.theorem_2_7_symmetric, [
    `Orlicz.theorem_2_7_measure,
    `Orlicz.body_image,
    `Orlicz.invariant_preimage]),
  (`Orlicz.theorem_2_7_general, [
    `Orlicz.theorem_2_7_symmetric,
    `Orlicz.theorem_2_7]),
  (`Orlicz.remark_2_2_a, [
    `Orlicz.primitive_power,
    `Orlicz.inv_power]),
  (`Orlicz.remark_2_2_b, [
    `Orlicz.fromOne_log,
    `Orlicz.segment_log,
    `Orlicz.strip_measure]),
  (`Orlicz.remark_2_2_c, [
    `Orlicz.finite_power,
    `Orlicz.tail_power]),
  (`Orlicz.remark_2_2_d, [
    `Orlicz.power_condition_d,
    `Orlicz.case_d_initial,
    `Orlicz.segment_power,
    `Orlicz.strip_measure]),
  (`Orlicz.remark_2_2_integral, [
    `Orlicz.Approx.Law.cont_primitive,
    `Orlicz.Approx.Law.mono,
    `Orlicz.segment_le]),
  (`Orlicz.Christoffel.elementary, [
    `ParabolicCurvature.normalizedRoot_structure]),
  (`Orlicz.theorem_2_1_power_geometric, [
    `Orlicz.theorem_2_1_geometric,
    `Orlicz.remark_2_2_a,
    `Orlicz.remark_2_2_b,
    `Orlicz.remark_2_2_c,
    `Orlicz.Stationary.power_measure]),
  (`Orlicz.theorem_2_6_power, [
    `Orlicz.theorem_2_6_even,
    `Orlicz.law_power]),
  (`Orlicz.theorem_2_7_power, [
    `Orlicz.theorem_2_7_symmetric,
    `Orlicz.law_power,
    `Orlicz.reciprocal_power])]

run_cmd do
  let env ← getEnv
  for (target, paths) in proofPaths do
    unless (env.find? target).isSome do throwError "Unknown theorem {target}"
    let proof := proofTerms env target
    for intermediate in paths do
      unless proof.contains intermediate do
        logError m!"Missing proof dependency {intermediate} in {target}"
    logInfo m!"Checked {paths.length} proof dependencies of {target}."

#print axioms Orlicz.theorem_2_1
#print axioms Orlicz.theorem_2_3_counterexample
#print axioms Orlicz.theorem_2_3_limit_set
#print axioms Orlicz.theorem_2_3_full_convergence_false
#print axioms Orlicz.theorem_2_3_subsequence
#print axioms Orlicz.theorem_2_3
#print axioms Orlicz.proposition_4_6
#print axioms Orlicz.theorem_2_7
#print axioms Orlicz.theorem_2_6
#print axioms Orlicz.Christoffel.theorem_5_1
#print axioms Orlicz.Scalar.local_existence
#print axioms Orlicz.Scalar.Maximal.long_time
#print axioms Orlicz.gradient_obstruction
#print axioms Orlicz.theorem_2_1_geometric
#print axioms Orlicz.theorem_2_3_geometric_of_gradient
#print axioms Orlicz.theorem_2_3_geometric_subsequence
#print axioms Orlicz.remark_2_4_subsequence
#print axioms Orlicz.principal_identities
#print axioms Orlicz.Nonlocal.short
#print axioms Orlicz.Nonlocal.existence
#print axioms Orlicz.Nonlocal.higher
#print axioms Orlicz.theorem_2_6_even
#print axioms Orlicz.theorem_2_7_group
#print axioms Orlicz.Christoffel.theorem_5_1_flow
#print axioms Orlicz.theorem_2_7_symmetric
#print axioms Orlicz.theorem_2_7_general
#print axioms Orlicz.remark_2_2_a
#print axioms Orlicz.remark_2_2_b
#print axioms Orlicz.remark_2_2_c
#print axioms Orlicz.remark_2_2_d
#print axioms Orlicz.remark_2_2_integral
#print axioms Orlicz.Christoffel.elementary
#print axioms Orlicz.theorem_2_1_power_geometric
#print axioms Orlicz.theorem_2_6_power
#print axioms Orlicz.theorem_2_7_power

#check Orlicz.theorem_2_1
#check Orlicz.theorem_2_3_counterexample
#check Orlicz.theorem_2_3_limit_set
#check Orlicz.theorem_2_3_full_convergence_false
#check Orlicz.theorem_2_3_subsequence
#check Orlicz.theorem_2_3
#check Orlicz.theorem_2_7
#check Orlicz.theorem_2_6
#check Orlicz.Christoffel.theorem_5_1
#check Orlicz.theorem_2_1_geometric
#check Orlicz.theorem_2_3_geometric_of_gradient
#check Orlicz.theorem_2_3_geometric_subsequence
#check Orlicz.theorem_2_6_even
#check Orlicz.theorem_2_7_group
#check Orlicz.Christoffel.theorem_5_1_flow
#check Orlicz.theorem_2_7_symmetric
#check Orlicz.theorem_2_7_general
#check Orlicz.theorem_2_1_power_geometric
#check Orlicz.theorem_2_6_power
#check Orlicz.theorem_2_7_power

/- The following examples fix the complete types of the principal geometric and
measure statements, including the extra premise in the length argument. -/
open Set Filter Topology MeasureTheory ConvexBody
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace Orlicz

example : ∀ {n : ℕ} {ϕ : ℝ → ℝ} {f : Profile n}
    {Z : C(Directions n,Ambient n)} {α : Directions n → Directions n}
    (_ : 0 < n) (_ : Paper.Smooth f) (_ : ∀ u, 0 < f u)
    (_ : Speed ϕ) (M : Surface n) (_ : InitialEmbedding M Z α)
    (_ : ∀ u, f (opposite u) = f u) (_ : OriginSymmetric M.K)
    (_ : EvenHypotheses (dataMeasure f) ϕ M),
    ∃ X : Path n, X.M 0 = M ∧ X.Normalized (dataMeasure f) ϕ ∧ X.D = Ici 0 ∧
      X.StartsAt f ϕ Z α ∧ (∀ t ∈ X.D, OriginSymmetric (X.M t).K) ∧
      ∃ L γ, X.Cluster f ϕ L γ ∧ OriginSymmetric L.K :=
  @theorem_2_1_geometric

example : ∀ {n : ℕ} {ϕ : ℝ → ℝ} {f : Profile n}
    {Z : C(Directions n,Ambient n)} {α : Directions n → Directions n}
    (_ : 0 < n) (_ : Paper.Smooth f)
    (_ : ∀ u, 0 < f u) (_ : Speed ϕ) (_ : SeparatedLimits f ϕ)
    (M : Surface n) (_ : InitialEmbedding M Z α),
    ∃ X : Path n, X.M 0 = M ∧ X.Local ∧ X.D = Ici 0 ∧ X.StartsAt f ϕ Z α ∧
      ∃ L, X.Cluster f ϕ L 1 :=
  @theorem_2_3_geometric_subsequence

example : ∀ {n : ℕ} {ϕ : ℝ → ℝ} {f : Profile n}
    {Z : C(Directions n,Ambient n)} {α : Directions n → Directions n}
    (_ : 0 < n) (_ : Paper.Smooth f)
    (_ : ∀ u, 0 < f u) (_ : Speed ϕ) (_ : SeparatedLimits f ϕ)
    (M : Surface n) (_ : InitialEmbedding M Z α)
    (_ : Path.GradientInequality (dataMeasure f) f ϕ (fromOne ϕ)),
    ∃ X : Path n, X.M 0 = M ∧ X.Local ∧ X.D = Ici 0 ∧ X.StartsAt f ϕ Z α ∧
      ∃ L, Stationary f ϕ L 1 ∧ SmoothLimit atTop X.M L :=
  @theorem_2_3_geometric_of_gradient

example :
    ∃ (f : Profile 2) (ϕ : ℝ → ℝ) (M : Surface 2) (Z : C(Directions 2,Ambient 2))
      (ν : Directions 2 → Directions 2) (X : Path 2) (ε a : ℝ),
      Paper.Smooth f ∧ (∀ u, 0 < f u) ∧ Speed ϕ ∧ SeparatedLimits f ϕ ∧
      Tendsto (fun s => s^2 * ϕ s) atTop (𝓝 0) ∧
      Tendsto (fun s => s^2 * ϕ s) (𝓝[>] 0) atTop ∧
      InitialEmbedding M Z ν ∧ X.M 0 = M ∧ X.Local ∧ X.D = Ici 0 ∧
      Nonempty (X.Evolution f ϕ) ∧ X.StartsAt f ϕ Z ν ∧
      0 < ε ∧ 0 < a ∧ a < Real.pi / 2 ∧ Counter.LimitArc X f ϕ ε a ∧
      (¬ Path.GradientInequality (dataMeasure f) f ϕ (fromOne ϕ)) ∧
      ∀ Y : Path 2, Y.Local → Y.D = Ici 0 → Y.StartsAt f ϕ Z ν →
        (∀ t, 0 ≤ t → Y.h t = X.h t) ∧ Counter.LimitArc Y f ϕ ε a ∧
        (¬ ∃ b : Directions 2 → ℝ, ∀ u, Tendsto (fun t => Y.h t u) atTop (𝓝 (b u))) ∧
        ¬ ∃ L, SmoothLimit atTop Y.M L :=
  theorem_2_3_counterexample

example :
    ¬ ∀ (f : Profile 2) (ϕ : ℝ → ℝ), Paper.Smooth f → (∀ u, 0 < f u) →
      Speed ϕ → SeparatedLimits f ϕ →
      ∀ (M : Surface 2) (Z : C(Directions 2,Ambient 2)) (ν : Directions 2 → Directions 2),
        InitialEmbedding M Z ν →
        ∃ X : Path 2, X.M 0 = M ∧ X.Local ∧ X.D = Ici 0 ∧ X.StartsAt f ϕ Z ν ∧
          ∃ L, Stationary f ϕ L 1 ∧ SmoothLimit atTop X.M L :=
  theorem_2_3_full_convergence_false

example :
    ∃ (f : Profile 2) (ϕ : ℝ → ℝ) (X : Path 2) (ε a : ℝ),
      Paper.Smooth f ∧ (∀ u, 0 < f u) ∧ Speed ϕ ∧
      Tendsto (fun s => s^2 * ϕ s) atTop (𝓝 0) ∧
      Tendsto (fun s => s^2 * ϕ s) (𝓝[>] 0) atTop ∧
      0 < ε ∧ 0 < a ∧ a < Real.pi / 2 ∧ X.D = Ici 0 ∧ X.SmoothTime ∧
      (∀ t : ℝ, 0 ≤ t → ∀ u, HasDerivWithinAt (fun s => X.h s u)
        (X.h t u * (f u * ϕ (X.h t u) * (X.M t).σ u - 1)) (Ici 0) t) ∧
      (∀ θ ∈ Icc (-a) a, ∃ L : Surface 2,
        (∀ u : Directions 2, L.h u = 1 + ε * (u.val 1 * (u.val 2)^2) +
          (1/4) * (Real.cos θ * u.val 0 + Real.sin θ * u.val 1)) ∧
        Stationary f ϕ L 1 ∧ ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
          (∀ i, 0 ≤ t i) ∧ SmoothLimit atTop (X.M ∘ t) L) ∧
      (∀ (t : ℕ → ℝ), Tendsto t atTop atTop → (∀ i, 0 ≤ t i) →
        ∀ b : Directions 2 → ℝ, (∀ u, Tendsto (fun i => X.h (t i) u) atTop (𝓝 (b u))) →
          ∃ θ ∈ Icc (-a) a, ∀ u : Directions 2,
            b u = 1 + ε * (u.val 1 * (u.val 2)^2) +
              (1/4) * (Real.cos θ * u.val 0 + Real.sin θ * u.val 1)) ∧
      ¬ ∃ b : Directions 2 → ℝ, ∀ u, Tendsto (fun t => X.h t u) atTop (𝓝 (b u)) :=
  theorem_2_3_limit_set

example : ∀ {n : ℕ} {f : Profile n}
    {Z : C(Directions n,Ambient n)} {α : Directions n → Directions n}
    (_ : 0 < n) (_ : Paper.Smooth f) (_ : ∀ u, 0 < f u)
    {p : ℝ} (_ : (n:ℝ)+1 < p) (M : Surface n) (_ : InitialEmbedding M Z α),
    ∃ X : Path n, X.M 0 = M ∧ X.Local ∧ X.D = Ici 0 ∧ X.StartsAt f (powerSpeed p) Z α ∧
      ∃ L, X.Cluster f (powerSpeed p) L 1 :=
  @remark_2_4_subsequence

example : ∀ (n : ℕ),
    ∃ ϕ, Speed ϕ ∧ SeparatedLimits (1 : Profile n) ϕ ∧
      ¬Path.GradientInequality (area n) 1 ϕ (fromOne ϕ) :=
  @gradient_obstruction

open Approx

example : ∀ {n : ℕ} {ϕ : ℝ → ℝ} {μ : Measure (Directions n)}
    [IsFiniteMeasure μ]
    (_ : 0 < n) (_ : Law ϕ)
    (_ : ∀ v : Directions n, ¬ μ.support ⊆ {u | ⟪v.val,u.val⟫ = 0})
    (_ : ∀ U, MeasurableSet U → μ (opposite '' U) = μ U),
    ∃ (K : Body n) (γ : ℝ), Admissible K ∧
      (fun x : Ambient n => -x) '' (K : Set (Ambient n)) = K ∧
      (∀ u, 0 < supp K u) ∧ 0 < γ ∧
      (areaMeasure n K).withDensity (fun u => ENNReal.ofReal (ϕ (supp K u))) =
        ENNReal.ofReal γ • μ :=
  @theorem_2_6_even

example : ∀ {n : ℕ} {ϕ : ℝ → ℝ} {μ : Measure (Directions n)}
    [IsFiniteMeasure μ]
    (_ : 0 < n) (_ : Law ϕ) (_ : Tendsto ϕ (𝓝[>] 0) atTop)
    (_ : ∀ v : Directions n, ¬ μ.support ⊆ {u | ⟪v.val,u.val⟫ ≤ 0}),
    ∃ (K : Body n) (γ : ℝ), Admissible K ∧ 0 < γ ∧
      areaMeasure n K = μ.withDensity (fun u => ENNReal.ofReal (γ * reciprocal ϕ (supp K u))) :=
  @theorem_2_7_general

example : ∀ {n : ℕ} {ϕ : ℝ → ℝ} {μ : Measure (Directions n)}
    [IsFiniteMeasure μ]
    (_ : 0 < n) (_ : Law ϕ) (_ : Tendsto ϕ (𝓝[>] 0) atTop)
    (_ : ∀ v : Directions n, ¬ μ.support ⊆ {u | ⟪v.val,u.val⟫ ≤ 0})
    (G : Subgroup (Ambient n ≃ₗᵢ[ℝ] Ambient n))
    (_ : ∀ R ∈ G, ∀ U, MeasurableSet U → μ (Newton.sphereIso R '' U) = μ U),
    ∃ (K : Body n) (γ : ℝ), Admissible K ∧
      (∀ R ∈ G, R '' (K : Set (Ambient n)) = K) ∧ 0 < γ ∧
      areaMeasure n K = μ.withDensity (fun u => ENNReal.ofReal (γ * reciprocal ϕ (supp K u))) :=
  @theorem_2_7_group

example : ∀ {n : ℕ} {ϕ : ℝ → ℝ} {μ : Measure (Directions n)}
    [IsFiniteMeasure μ]
    (_ : 0 < n) (_ : Law ϕ) (_ : Tendsto ϕ (𝓝[>] 0) atTop)
    (_ : ∀ v : Directions n, ¬ μ.support ⊆ {u | ⟪v.val,u.val⟫ ≤ 0}),
    ∃ (K : Body n) (γ : ℝ), Admissible K ∧ 0 < γ ∧
      areaMeasure n K = μ.withDensity (fun u => ENNReal.ofReal (γ * reciprocal ϕ (supp K u))) ∧
      ∀ R : Ambient n ≃ₗᵢ[ℝ] Ambient n,
        (∀ U, MeasurableSet U → μ (Newton.sphereIso R '' U) = μ U) →
          R '' (K : Set (Ambient n)) = K :=
  @theorem_2_7_symmetric

namespace Christoffel
open ParabolicCurvature ParabolicCurvature.Analysis ParabolicCurvature.Evolution

example : ∀ {n k : ℕ} {p : ℝ} {F : (Fin n → ℝ) → ℝ} {f : Ambient n → ℝ}
    (_ : 0 < n) (_ : 0 < k) (_ : (k:ℝ)+1 < p)
    (_ : PositiveSmooth f) (_ : SphericalTest f (p+k-1) 1) (_ : Assumption51 F),
    ∃ M : EuclideanSurface n, ∀ x : Directions n,
      f x.val * M.s x ^ (1-p) * F (fun i => (M.κ x i)⁻¹) ^ k = 1 :=
  @theorem_5_1

example : ∀ {n k : ℕ} {p : ℝ} {F : (Fin n → ℝ) → ℝ} {f : Ambient n → ℝ}
    (_ : 0 < n) (_ : 0 < k) (_ : (k:ℝ)+1 < p)
    (_ : PositiveSmooth f) (_ : SphericalTest f (p+k-1) 1) (_ : Assumption51 F),
    ∃ (a : ℝ) (u : ℝ → Ambient n → ℝ) (g : Ambient n → ℝ)
      (W : Motion.Parametrized k p f F a u) (M : EuclideanSurface n),
      0 < a ∧ Analysis.Converges u g ∧
      (∀ x : Directions n, Tendsto (fun t => Embedding.support (W.x t) x) atTop (𝓝 (M.s x))) ∧
      (∀ x : Directions n, M.s x = g x.val) ∧
      ∀ x : Directions n, f x.val * M.s x ^ (1-p) * F (fun i => (M.κ x i)⁻¹) ^ k = 1 :=
  @theorem_5_1_flow

end Christoffel
end Orlicz

run_cmd logInfo "Checked the complete types of 14 principal statements."
