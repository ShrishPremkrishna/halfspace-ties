import Half.Threshold
import Half.XMain
import Half.ZMain
import Half.ZaLarge
import Half.RMain
import Half.YMain
import Half.Remarks
import Half.Examples
import Half.RemarksTies
import Half.RemarksText
import Half.HeadMain
import Half.HeadRemarks
import Half.HeadExplicit

/-! Prints the definitions in the theorems and in the examples, their statements and their axioms; `check.sh` compares the output with `audit.txt`. -/

#print Halfspace.Cube
#print Halfspace.sg
#print Halfspace.lin
#print Halfspace.Ex
#print Halfspace.W
#print Halfspace.dot
#print Halfspace.sd
#print Halfspace.H
#print Halfspace.Delta
#print Halfspace.IsPair
#check @Halfspace.large_coefficients
#check @Halfspace.exists_large
#check @Halfspace.large_coefficients_explicit
#check @Halfspace.exists_large_explicit
#check @Halfspace.large_coefficients_3000
#check @Halfspace.exists_large_3000
#check @Halfspace.regular_halfspaces
#check @Halfspace.regular_halfspaces_threshold
#check @Halfspace.regular_halfspaces_explicit
#check @Halfspace.regular_halfspaces_threshold_explicit
#check @Halfspace.regular_halfspaces_3000
#check @Halfspace.regular_halfspaces_threshold_3000
#check @Halfspace.exists_regular
#check @Halfspace.Delta_small
#check @Halfspace.pair_sd
#check @Halfspace.pair_H
#check @Halfspace.pair_Delta
#check @Halfspace.majority_even
#check @Halfspace.majority_odd
#print axioms Halfspace.large_coefficients
#print axioms Halfspace.exists_large
#print axioms Halfspace.large_coefficients_explicit
#print axioms Halfspace.exists_large_explicit
#print axioms Halfspace.large_coefficients_3000
#print axioms Halfspace.exists_large_3000
#print axioms Halfspace.regular_halfspaces
#print axioms Halfspace.regular_halfspaces_threshold
#print axioms Halfspace.regular_halfspaces_explicit
#print axioms Halfspace.regular_halfspaces_threshold_explicit
#print axioms Halfspace.regular_halfspaces_3000
#print axioms Halfspace.regular_halfspaces_threshold_3000
#print axioms Halfspace.exists_regular
#print axioms Halfspace.Delta_small
#print axioms Halfspace.pair_sd
#print axioms Halfspace.pair_H
#print axioms Halfspace.pair_Delta
#print axioms Halfspace.majority_even
#print axioms Halfspace.majority_odd
#check @Halfspace.flat_threshold
#check @Halfspace.flat_radius
#check @Halfspace.flat_example
#print axioms Halfspace.flat_threshold
#print axioms Halfspace.flat_radius
#print axioms Halfspace.flat_example
#print axioms Halfspace.FlatCert.cert6
#print axioms Halfspace.FlatCert.cert8
#print axioms Halfspace.FlatCert.cert10
#print Halfspace.dimBound
#check @Halfspace.bounded_dimension_reduction
#print axioms Halfspace.bounded_dimension_reduction
#print Halfspace.tieProb
#check @Halfspace.majority_on_ties
#check @Halfspace.majority_on_ties_limit
#check @Halfspace.majority_on_ties_excess
#check @Halfspace.uncovered_seven
#print axioms Halfspace.majority_on_ties
#print axioms Halfspace.majority_on_ties_limit
#print axioms Halfspace.majority_on_ties_excess
#print axioms Halfspace.uncovered_seven
#check @Halfspace.homogeneous_mean_zero
#check @Halfspace.odd_majority_weight
#check @Halfspace.odd_majority_limit
#check @Halfspace.even_majority_weight
#check @Halfspace.even_majority_deficit
#check @Halfspace.odd_majority_decreasing
#check @Halfspace.tie_gap_bounds
#check @Halfspace.tie_gap_limit
#check @Halfspace.slice_deficit
#check @Halfspace.regular_dimension
#check @Halfspace.large_dimension
#check @Halfspace.unspecified_dimension
#check @Halfspace.seven_weight
#print axioms Halfspace.homogeneous_mean_zero
#print axioms Halfspace.odd_majority_weight
#print axioms Halfspace.odd_majority_limit
#print axioms Halfspace.even_majority_weight
#print axioms Halfspace.even_majority_deficit
#print axioms Halfspace.odd_majority_decreasing
#print axioms Halfspace.tie_gap_bounds
#print axioms Halfspace.tie_gap_limit
#print axioms Halfspace.slice_deficit
#print axioms Halfspace.regular_dimension
#print axioms Halfspace.large_dimension
#print axioms Halfspace.unspecified_dimension
#print axioms Halfspace.seven_weight
