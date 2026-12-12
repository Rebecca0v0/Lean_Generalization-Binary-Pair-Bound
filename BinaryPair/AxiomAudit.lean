import BinaryPair
import Lean.Util.CollectAxioms

/-! Axiom reports for the complete library, including the interval certificates. -/
#print axioms BinaryPair.TransferMap.transfer
#print axioms BinaryPair.Pair.hellinger_identity
#print axioms BinaryPair.extended_transfer
#print axioms BinaryPair.theorem1
#print axioms BinaryPair.theorem1_eq_iff
#print axioms BinaryPair.sharp_maximum
#print axioms BinaryPair.variance_bound
#print axioms BinaryPair.variance_eq_iff
#print axioms BinaryPair.Pair.chiSquare_eq_variance_div
#print axioms BinaryPair.Pair.chiSquare_eq_localCoefficient
#print axioms BinaryPair.Pair.chiSquare_eq_zero_iff
#print axioms BinaryPair.chiSquare_bound
#print axioms BinaryPair.chiSquare_eq_iff
#print axioms BinaryPair.weighted_chiSquare_maximum
#print axioms BinaryPair.bernoulliKL_data_processing
#print axioms BinaryPair.sstar_mem_formula
#print axioms BinaryPair.ChenNair.phi_continuousAt_one
#print axioms BinaryPair.ChenNair.right_inverse
#print axioms BinaryPair.AsymmetricChannel.sstar_bounds
#print axioms BinaryPair.phi_fourth_expansion
#print axioms BinaryPair.AsymmetricChannel.eventually_violation
#print axioms BinaryPair.conjecture1
#print axioms BinaryPair.criticalBeta_lt_two
#print axioms BinaryPair.exists_uniform_violation
#print axioms BinaryPair.admissible_half_half
#print axioms BinaryPair.criticalBeta_maximum
#print axioms BinaryPair.admissibleRegion_compact
#print axioms BinaryPair.criticalBeta_continuousWithinAt_right
#print axioms BinaryPair.admissible_two_iff
#print axioms BinaryPair.criticalBeta_mono
#print axioms BinaryPair.criticalBeta_isGreatest
#print axioms BinaryPair.criticalBeta_eq_two_iff
#print axioms BinaryPair.theorem2
#print axioms BinaryPair.eta_optimal
#print axioms BinaryPair.theorem3
#print axioms BinaryPair.corollary2
#print axioms BinaryPair.counterexample_violation
#print axioms BinaryPair.not_admissible_half_two
#print axioms BinaryPair.theorem2_dsbs_equality
#print axioms BinaryPair.entropy_half_bias
#print axioms BinaryPair.counterexampleExcess_continuousOn
#print axioms BinaryPair.counterexampleExcess_existsUnique_zero
#print axioms BinaryPair.failure_below_criticalIndex
#print axioms BinaryPair.proposition3_iff_strictAnti
#print axioms BinaryPair.Pair.localCoefficient_maximum
#print axioms BinaryPair.Pair.interior_sstar_eq_eta_iff
#print axioms BinaryPair.constantChannelExample_equality_nonunique
#print axioms BinaryPair.Pair.entropy_cubic_decomposition_rational
#print axioms BinaryPair.shannon_curvature_ratio
#print axioms BinaryPair.shannon_cubic_coefficient
#print axioms BinaryPair.weakCubicRemainder_not_isBigO_fourth_right
#print axioms BinaryPair.weakShannonRemainder_eq_entropy
#print axioms BinaryPair.weakShannonRemainder_div_cube_tendsto
#print axioms BinaryPair.weakShannonRemainder_isBigO_cube
#print axioms BinaryPair.weakShannonRemainder_not_isBigO_fourth_right
#print axioms BinaryPair.weakShannonRemainder_eq_rational
#print axioms BinaryPair.weakShannonActualRemainder_div_cube_tendsto
#print axioms BinaryPair.weakShannonActualRemainder_not_isBigO_fourth
#print axioms BinaryPair.weakShannonActualRemainder_isBigO_cube
#print axioms BinaryPair.normalizedCounterexampleExcess_strictAnti
#print axioms BinaryPair.counterexampleExcess_strictAnti_before_critical
#print axioms BinaryPair.proposition3_iff_strictAnti_after_critical
#print axioms BinaryPair.deriv2_phi
#print axioms BinaryPair.kappa_of_ne_one
#print axioms BinaryPair.curvatureRatio_scaled_tendsto
#print axioms BinaryPair.curvatureRatio_unbounded
#print axioms BinaryPair.curvatureRatio_not_le_one
#print axioms BinaryPair.curvatureRatio_two_maximum
#print axioms BinaryPair.IntervalCertificate.derivative_partition_checked
#print axioms BinaryPair.IntervalCertificate.checkedCover_covers
#print axioms BinaryPair.IntervalCertificate.fine_sign_arithmetic
#print axioms BinaryPair.IntervalCertificate.strictAnti_of_derivativeSoundness
#print axioms BinaryPair.IntervalCertificate.proposition3_of_derivativeSoundness
#print axioms BinaryPair.IntervalCertificate.criticalIndex_bracket_of_boundarySoundness
#print axioms BinaryPair.phi_quadraticResidual_isLittleO
#print axioms BinaryPair.phi_ratio_tendsto_center
#print axioms BinaryPair.transport_increment_le_center
#print axioms BinaryPair.deriv2_phi_le_center_ratio
#print axioms BinaryPair.curvatureRatio_le_one
#print axioms BinaryPair.curvatureRatio_maximum_iff
#print axioms BinaryPair.curvatureRange_bddAbove_iff
#print axioms BinaryPair.WeakChannel.pair_entropy
#print axioms BinaryPair.WeakChannel.entropy_quadratic_isLittleO
#print axioms BinaryPair.WeakChannel.entropy_div_square_tendsto
#print axioms BinaryPair.transport_ratio_lt_center
#print axioms BinaryPair.curvatureRatio_lt_one
#print axioms BinaryPair.curvatureRatio_eq_one_iff_shannon_or_half
#print axioms BinaryPair.Certificate.Interval.mem_round
#print axioms BinaryPair.Certificate.mem_expPoint
#print axioms BinaryPair.Certificate.mem_logHint
#print axioms BinaryPair.Certificate.relativeFunction_error
#print axioms BinaryPair.Certificate.hasDerivAt_counterexampleExcess_regular
#print axioms BinaryPair.Certificate.Expr.eval_sound
#print axioms BinaryPair.counterexampleExcess_derivativeSoundness
#print axioms BinaryPair.counterexampleExcess_boundarySoundness
#print axioms BinaryPair.counterexampleExcess_strictAnti
#print axioms BinaryPair.proposition3
#print axioms BinaryPair.criticalIndex_decimal_bracket


-- Numerical evidence introduces no new assumptions. In particular this
-- excludes sorryAx and any axiom that would trust a compiled decision.
open Lean BinaryPair in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound,
    ``ChenNair.lower_transfer, ``ChenNair.upper_transfer, ``Guo.sharp,
    ``Guo.sharp_eq_iff, ``Guo.z_channel]
  for decl in #[``proposition3, ``criticalIndex_decimal_bracket] do
    let unexpected := (← collectAxioms decl).filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "{decl} depends on unexpected axioms {unexpected}"
