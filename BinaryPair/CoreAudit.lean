import BinaryPair.Core
import Lean.Util.CollectAxioms

/-!
# Regression checks for the trust boundary

Run this module independently of the numerical certificates. The first group
allows only Lean's standard foundations. The second allows the two transfer
results. The final group allows the six paper inputs in Trusted.lean.
Any dependency outside the respective list fails the build.
-/

open Lean BinaryPair in
run_cmd do
  let foundational := #[``propext, ``Classical.choice, ``Quot.sound]
  let withTransfer := foundational ++ #[``ChenNair.lower_transfer, ``ChenNair.upper_transfer]
  let withPapers := withTransfer ++ #[
    ``Guo.sharp, ``Guo.sharp_eq_iff, ``Guo.z_channel, ``Guo.interior_channel]
  let independent := #[
    ``ChenNair.phi_mem, ``ChenNair.phi_strictAnti, ``ChenNair.left_inverse,
    ``ChenNair.right_inverse, ``ChenNair.phi_continuousAt_one,
    ``bernoulliKL_data_processing, ``Guo.sstar_mem, ``Guo.independent_sstar,
    ``Pair.chiSquare_eq_localCoefficient, ``Pair.chiSquare_eq_zero_iff,
    ``WeakChannel.entropy_div_square_tendsto, ``curvatureRatio_unbounded,
    ``weakShannonActualRemainder_not_isBigO_fourth,
    ``AsymmetricChannel.sstar_bounds, ``phi_fourth_expansion,
    ``AsymmetricChannel.eventually_violation, ``conjecture1,
    ``admissibleIndices_closed, ``criticalBeta_isGreatest,
    ``criticalBeta_lt_two, ``exists_pair_violating_near_two, ``admissibleOuterIndices_closed,
    ``binaryEntropy_le_hellinger, ``hellinger_le_sstar, ``admissible_half_half]
  let transferred := #[
    ``theorem3, ``admissible_half, ``admissibleIndices_eq_Icc, ``criticalBeta_maximum,
    ``criticalBeta_mem_below_one, ``criticalBeta_mono, ``criticalBeta_upperSemicontinuousOn,
    ``criticalBeta_continuousWithinAt_right, ``exists_uniform_violation, ``admissibleRegion_compact]
  let results := #[
    ``theorem1, ``theorem1_eq_iff, ``theorem2, ``corollary2,
    ``sharp_maximum, ``chiSquare_bound, ``chiSquare_eq_iff, ``weighted_chiSquare_maximum,
    ``admissible_two_iff, ``criticalBeta_eq_two_iff, ``admissibleOuterIndices_eq_Icc,
    ``counterexampleExcess_existsUnique_zero, ``failure_below_criticalIndex,
    ``curvatureRatio_maximum_iff]
  for (decls, allowed) in [(independent, foundational), (transferred, withTransfer),
      (results, withPapers)] do
    for decl in decls do
      let unexpected := (← collectAxioms decl).filter fun ax => !allowed.contains ax
      unless unexpected.isEmpty do
        throwError "{decl} depends on unexpected axioms {unexpected}"

#print axioms BinaryPair.conjecture1
#print axioms BinaryPair.admissible_half_half
#print axioms BinaryPair.criticalBeta_maximum
#print axioms BinaryPair.admissible_two_iff
#print axioms BinaryPair.criticalBeta_lt_two
#print axioms BinaryPair.chiSquare_eq_iff
