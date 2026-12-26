# From the paper to the Lean statements

The tables use names relative to `Halfspace`. Each file name refers to a module in [lean/Half](lean/Half). See [the proof guide](lean/PROOF.md) for the flow of the argument and [the verification instructions](lean/README.md) for the kernel checks. A row for an intermediate calculation points to the declaration containing the calculation or to the ingredients combined there. Private auxiliary lemmas are listed by their source names.

The constant `k0` is κ = √(2/π). The paper's central mass is `tieProb n` or `Y.pn n` at even integers, and `pm t` is the real-exponent period mean. The index `none` represents the constant in a majority or the negative threshold in a coefficient list. The definition `W` uses zero on ties. Affine statements spell out the fixed tie value and include the squared mean.

## Theorems

| Statement | Lean | File |
|---|---|---|
| Theorem 1.1 | `flat_threshold` | YMain |
| (1.1), cube conventions and symmetry of the homogeneous sign | `sg`, `lin`, `Ex`, `W`, `homogeneous_mean_zero` | Defs, Defs, Defs, Defs, RemarksText |
| Optimality of the constant along odd majority | `odd_majority_weight`, `odd_majority_limit` | RemarksText |
| Theorem 1.1, existence of a three-bit example (the proof uses a third bit to decide the ties of two) | `flat_example` | YMain |
| Corollary 1.2 and why its hypothesis implies that of Theorem 1.1 | `flat_radius`, `Y.radius_agree` | YMain, YaRadius |
| The nonzero parity margin | `Y.level_lower` | YaRadius |
| (1.2) and the deficit limit | `even_majority_weight`, `even_majority_deficit` | RemarksText |
| (1.4), strict bounds and limit of the squared slice target | `tie_gap_bounds`, `tie_gap_limit` | RemarksText |
| Odd free-block weights strictly decrease | `odd_majority_decreasing` | RemarksText |
| Free-block correlations and the weight on the balanced slice | `coef_symm`, `coef_odd`, `free_weight` | Examples, Examples, RemarksTies |
| The remark after (1.4): the weight and successive limits in q and n | `majority_on_ties`, `majority_on_ties_limit`, `majority_on_ties_excess` | RemarksTies |
| sgn(4x₁+3x₂+2x₃+2x₄+2x₅+x₆+x₇) has no ties and agrees with no majority | `uncovered_seven` | RemarksTies |
| Seven-bit correlations and exact weight 173/256 | `signedSum_spec`, `seven_coef`, `seven_weight` | RemarksText |
| Figure 1, lower bounds on the two dimensions | `regular_dimension`, `large_dimension` | RemarksText |
| Theorem 1.3 (i), (ii) | `regular_halfspaces_3000`, `regular_halfspaces_threshold_3000` | ZMain |
| Theorem 1.3: vectors that satisfy the hypotheses exist | `exists_regular` | Remarks |
| Theorem 1.4 | `large_coefficients_3000` | ZaLarge |
| Theorem 1.4, examples with at least m entries equal to 2σ for thresholds of magnitude at most 2 | `exists_large_3000` | ZaLarge |
| Theorem 1.5 and (1.6), with (1.5) as `dimBound` | `bounded_dimension_reduction`, `dimBound` | RMain |
| Unspecified dimension in place of (1.5) | `unspecified_dimension` | RemarksText |
| Consequence of the squared slice bound, an error at most 1/n² | `slice_deficit`, `Y.form_lower`, `Y.weight_first` | RemarksText, YbMoments, YaLinear |
| (1.7), real period mean, recurrence for t > 1 and agreement at positive even integers | `pm`, `pm_rec`, `pm_two`, `Y.pn_even`, `Y.tie_pm` | HeadTrig, HeadWallis, HeadWallis, YaNorm, YaNorm |
| (1.8) and (1.9), Khintchine and integral formulas | `szarek`, `abs_eq_int`, `k0_eq_int`, `moment_eq` | Szarek, Fourier1d, Fourier1d, Moment |
| Linear and orthogonal tests on the cube and slice product | `dot_cs`, `bessel`, `Ex_mul_lin`, `W_ge`, `Y.E_form`, `Y.weight_ge` | Basic, Cube, Cube, Cube, YaLinear, YaLinear |

## Majority

| Statement | Lean | File |
|---|---|---|
| Section 2, removing ties, adding a bit, reflections | `Y.remove_ties`, `Y.affine`, `Y.homogeneous_flat` | YaAffine, YaAffine, YaTransport |
| Section 2, odd n | `majority_odd` | Examples |
| (1.3); reduction of Theorem 1.1 to Proposition 2.1 | `Y.weight_identity`, `Y.block_bound` | YaBlock |
| Balanced slice mass and correlations of the selected block | `Y.slice_card`, `Y.block_coef`, `Y.split_block`, `Y.Ex_coordinate`, `Y.chiX_total` | YaMean, YaBlock, YaBlock, YaBlock, YaLinear |
| Proposition 2.1 (`Y.SliceBound` is its statement) | `Y.all_slices`, `Y.phase_round` | YaGlue, YdRound |
| Section 2, normalized forms | `Y.normalized_bound` | YaNorm |
| (2.1); (2.2) | `Y.pn_wallis`; `Rw_pm` | YaNorm, HeadWallis |
| Wallis recurrence, bounds at integer and real exponents | `tie_succ`, `tie_lim`, `tie_upper`, `tie_lower`, `pm_three`, `pm_wallis`, `pm_low`, `Rw_step`, `pm_rec_sq` | Examples, Examples, Examples, Examples, HeadWallis, HeadWallis, HeadWallis, HeadWallis, HeadWallis |
| Monotonicity of the period mean | `pm_anti` | HeadTrig |
| Lemma 2.2, pointwise test and comparison of ρ and α | `Y.pair_point`, `Y.trial_order` | YbScalar |
| Projection of a pair and strict positivity of the transverse component | `Y.PairData.zero`, `Y.pair_decomp`, `Y.pair_positive`, `Y.PairData.project` | YbProject |
| Lemma 3.1 | `Y.cube_bound` | YaCube |
| its parts (a), (b), (c) | `Y.cube_integral`, `Y.pair_moment`, `Y.pair_weight` | YaIntegral, YaPair, YaPair |
| (3.1), the inequality ≥ | `int_cos_rpow` | HeadTrig |
| Folding and integration by parts | `lfold_mul`, `inv_sin_sq_le_tsum`, `int_cos_div_sin` | HeadFold, HeadFold, HeadTrig |
| Cube weight test and the three numerical ranges | `Y.radius_le`, `Y.radius_pm`, `Y.radius_lower`, `Y.pair_numeric`, `Y.integral_split`, `Y.cube_row`, `Y.cube_unit` | YaIntegral, YaIntegral, YaCube, YaCube, YaCube, YaCube, YaCube |
| Largest coordinate, oriented pair and merged signs | `abs_le_first`, `Y.oriented_pair`, `Y.sign_dot`, `pair_lower` | Szarek, YaPair, YaPair, Szarek |
| Proposition 2.1 for n = 2, 4 | `Y.slice_two`, `Y.slice_four` | YaSmall |
| Shifts, their correlations and the difference bound | `Y.bias_neg`, `Y.vec_neg`, `Y.shift_weight`, `Y.two_shifts`, `Y.vec_diff` | YaShifts |
| Odd parts and the ordered shift comparison | `Y.odd_vec`, `Y.odd_point`, `Y.vec_order` | YaShifts |
| Enumerating the balanced points and combining three tests | `Y.weight_two`, `Y.weight_four`, `Y.distances`, `Y.combine_three` | YaEnumerate, YaEnumerate, YaSmall, YaSmall |
| (4.1) | `Y.form_mixed` | YbCancel |
| Off-diagonal covariance and swap sums | `Y.slice_cov`, `Y.swaps_sum`, `Y.swaps_sq`, `Y.swaps_four` | YbVariance, YbSwap, YbSwap, YbSwap |
| (4.2) | `Y.op_form`, `Y.gamma_form`, `Y.op_sq`, `Y.op_abs` | YbWalk |
| (4.3) | `Y.third_raw` | YbThird |
| Lemma 4.1 (i), (ii), (iii) | `Y.form_second`, `Y.form_third`, `Y.form_lower`, `Y.form_fourth` | YbVariance, YbThird, YbMoments, YbFourth |
| Symmetry of the operator and the tilted third moment | `Y.op_symm`, `Y.third_slice`, `Y.free_shift`, `Y.tilted`, `Y.tilted_bound` | YbWalk, YbThird, YbThird, YbThird, YbThird |
| Scalar inequalities for the moment bounds | `Y.max_anticorr`, `Y.third_absorb`, `Y.third_pure`, `Y.moment_lower`, `Y.fourth_pure` | YbMomAlg |
| Fourth moment by symmetrization and the fourth powers of the changes | `Y.fourth_identity`, `Y.fourth_bit`, `Y.fourth_change`, `Y.slice_fourth` | YbFourth |
| Lemma 4.2, the four rows (last row for n ≥ 12 with B = 0.20) | `Y.free_pair`, `Y.same_pair`, `Y.mixed_pair`, `Y.opposite_pair` | YbFree, YbSame, YbMixed, YbPairs |
| Lemma 4.2, last row: the exchange argument | `Y.swap_point`, `Y.swapped_bound` | YbExchange, YbAgree |
| Mismatch probability, centering after exchange and the constant 0.20 | `Y.mismatch_prob`, `Y.mismatch_lower`, `Y.swapped_norm`, `Y.m0_lb`, `Y.match_lower` | YbOpp, YbOpp, YbAgree, YbAgree, YbAgree |
| Counting the marked exchanges | `Y.sum_match`, `Y.sum_mismatch`, `Y.marked_mean` | YbExchange |
| Lemma 4.3 | `Y.inverse_moment`, `Y.phase_mean`, `Y.large_inverse`, `Y.SmallCase.scalar` | YbMoments, YcPhase, YcBounds, YcBounds |
| (4.4) | `Y.phase_point` | YcPhase |
| Degree-six estimate and subdivision near one | `Y.cos_six`, `Y.phase_near` | YcPhase |
| Section 5, steps 1 and 2 | `Y.SmallCase.free_trial`, `Y.SmallCase.same_trial`, `Y.SmallCase.mixed_trial`, `Y.at_most_one` | YcTrials, YcTrials, YcTrials, YcRadius |
| Section 5, step 3 and (5.1) | `Y.SmallCase.retain` | YcRetain |
| Retained bit, clipping and the single-coordinate test | `Y.clipped_le`, `Y.clipped_one`, `Y.free_single`, `Y.slice_single` | YcRetain |
| Trial parameters, phase error and sorting the retained coefficients | `Y.Trial.lt`, `Y.SmallCase.distance`, `Y.scale_limits`, `Y.lattice_error`, `Y.orient`, `Y.SmallCase.impossible` | YcTrials, YcRadius, YcRadius, YcRadius, YcSort, YcSort |
| Matrix test and its implication for the norm | `FlatCert.check`, `FlatCert.matrix_sound` | YcCheck, YcMatrix |
| Choices in the certificate and the quadratic form | `FlatCert.choices_le`, `FlatCert.quad_Q`, `FlatCert.quad_gap` | YcChoices, YcMatrix, YcMatrix |
| Lemma 5.1; the data | `FlatCert.sound`, `FlatCert.cert6`, `FlatCert.cert8`, `FlatCert.cert10` | YcSound, YcData6, YcData8, YcData10 |
| Proposition 2.1 for n = 6, 8, 10; for n ≥ 12 | `Y.slice_small`, `Y.slice_large` | YcSmall, YaLarge |
| Section 6, step 1: matchings | `Y.Matching.cos_bound`, `Y.Matching.second_cost`, `Y.Matching.exp_minorant`, `Y.Matching.mean_lt` | YdCosine, YdMoments, YdMean, YdMean |
| Sampling the slice and bounds on edge probabilities | `Y.perm_mean`, `Y.Matching.sm_matching`, `Y.Matching.edge_mean`, `Y.Matching.joint` | YaPerm, YdCosine, YdEdges, YdEdges |
| Cosine energy, phase shift and the mean bound | `Y.Matching.cos_product`, `Y.Matching.avg_cost`, `Y.Matching.avg_lt_one`, `Y.Matching.double_loss`, `Y.Matching.shift_loss`, `Y.Matching.direction` | YdCosine, YdMoments, YdMean, YdShift, YdShift, YdShift |
| (6.1) and the matching cost with the free bits | `Y.large_weight`, `Y.large_inverse`, `Y.large_phase`, `Y.Matching.second_shift` | YcBounds, YcBounds, YcBounds, YdMoments |
| Section 6, step 1: the angle and (6.2) | `Y.Matching.shift_cost`, `Y.Matching.round_energy`, `Y.Matching.round_shift` | YdShift, YdRound, YdRound |
| Section 6, step 2 | `Y.residue_parity`, `Y.err_lower`, `Y.residue_small` | YaParity |
| Rounding error and second moment before the parity improvement | `Y.err_upper`, `Y.second_range`, `Y.err_mean` | YaParity |
| Section 6, step 3 | `Y.length_bound`, `Y.length_slice`, `Y.length_two` | YaLength |
| Centering and lower bounds for the projected energy | `Y.recenter`, `Y.total_cases`, `Y.projected_energy`, `Y.projected_lower` | YaInteger |
| Squared-length estimate and projection distance | `Y.weighted_norm`, `Y.length_cases`, `Y.projected_close` | YaLength |
| Pair extraction, projection threshold and contradiction at 0.51 | `Y.extract_two`, `Y.close_proj`, `Y.close_weight` | YbExtract |
| Section 6, step 4 | `Y.pair_close` | YbClose |

## Small coefficients

| Statement | Lean | File |
|---|---|---|
| Proposition 7.1 (`Z.Goal` is its statement) | `Z.homogeneous`, `Z.locate` | ZMain, ZaAssembly |
| The four lattice profiles and the test at radius R | `Z.Base`, `Z.Inner`, `Z.Double`, `Z.Win`, `Z.Local` | ZInterface |
| Reflection and the cosine product bound | `X.reflect`, `D_neg_eq`, `D_add_le`, `D_sub_le`, `abs_prod_cos_le` | XaAssembly, Dist, Dist, Dist, Dist |
| Shifted Gaussian integral and its monotonicity | `Q`, `Q_zero`, `Q1_zero`, `Q_deriv`, `Q1_deriv`, `X.Q_lower`, `X.Q_mono` | QFun, QFun, QFun, QFun, QFun, XaThreshold, XaThreshold |
| Theorem 1.3 from Proposition 7.1 | `Z.homogeneous_small`, `Z.threshold`, `Z.Q_gain` | ZaThreshold |
| Fourth sum at a uniform cutoff, mean and weight with an added sign | `X.fourth_le`, `mean_cons`, `W_cons` | XaThreshold, Threshold, Threshold |
| Lemma 7.2 | `tail_transfer`, `X.mean_error` | HeadTail, XaThreshold |
| Near and far estimates for the product | `near_ge`, `near_le`, `near_diff_le`, `exp_D_le`, `int_dpi`, `int_div_sq_le`, `tail_one`, `tail_all` | Moments, Moments, Moments, Tail, Tail, Tail, HeadTail, HeadTail |
| Lemma 7.3 | `Z.residual_gain` | ZcResidual |
| Signed moment, intermediate range and the exponential tail | `Z.signed_moment`, `Z.Normal.before`, `Z.Normal.signed_tail`, `Z.tail_eighth` | ZcResidual, ZcResidual, ZcResidual, ZaTail |
| Gaussian and near-product estimates | `gm2`, `gm4`, `gm6`, `near_diff_ge` | Moments |
| B > 0 implies D ≤ 6.5 and an even integer vector | `Z.residual_small`, `Z.residual_even` | ZaWindow |
| γ at a difference of two times | `Z.gamma_sub` | ZaPeak |
| Lemma 7.4 and (7.1) | `Z.Normal.window`, `Z.Window.close`, `Z.Center.near`, `Z.Center.crude`, `Z.Center.sharp` | ZaWindow, ZaWindow, ZaPeak, ZaPeak, ZaPeak |
| Stable coordinates and projection center | `Z.Normal.ordinary_dist`, `Z.Normal.discard`, `Z.Normal.stable_same`, `Z.Normal.kept`, `Z.Normal.center` | ZaWindow, ZaPeak, ZaPeak, ZaPeak, ZaPeak |
| (7.2) | `Z.Window.regular`, `Z.Window.sharp` | ZaIntegral |
| (7.3) | `Z.Window.rest` | ZaIntegral |
| Integrated majorant, telescoping sum and first-interval estimate | `Z.bell`, `Z.telescope`, `Z.Window.suffices` | ZaIntegral, ZaIntegral, ZaSelect |
| (7.4) and Proposition 7.5 (`Z.Local` is its statement) | `Z.close`, `Z.even_inner`, `Z.odd_inner`, `Z.even_late`, `Z.doubled` | ZcClose, ZcClose, ZcSupport, ZcSupport, ZcSupport |
| From a contact to W(a) | `Z.Contact.finish`, `Z.abs_contact` | ZaContact |
| Contact size, entry bounds and fourth moments | `Z.Contact.root`, `Z.Contact.norm`, `Z.Contact.zle`, `Z.Contact.coord`, `Z.compare_fourth`, `Z.perturb_fourth`, `Z.Contact.theta_ge`, `Z.Contact.theta_le` | ZaContact, ZaContact, ZaContact, ZaContact, ZaFourth, ZaFourth, ZaFourth, ZaFourth |
| Selection (a), (b) | `Z.Normal.select`, `Z.Window.contact`, `Z.Late.finish` | ZaSelect, ZaSelect, ZaFourth |
| Selection (c) | `Z.reference_four`, `Z.reference_one`, `Z.Early.reference`, `Z.Reference.inner`, `Z.Reference.odd` | ZcReference, ZcReference, ZcReference, ZaInner, ZaInner |
| Scales and entry bounds at ordinary and doubled frequency | `Z.Reference.scale`, `Z.Reference.coeffs`, `Z.Reference.distance` | ZaInner, ZaInner, ZcCounts |
| Separation from the ones and upper bounds on the scale | `Z.inner_gap`, `Z.Contact.many`, `Z.Reference.scale`, `Z.Reference.coeffs`, `Z.Reference.single` | ZaInner |
| (7.5) | `Z.Reference.away` | ZaInner |
| Selection (d), with (7.6) in the proof of `Z.Reference.pair` | `Z.Reference.near`, `Z.Reference.bin`, `Z.Reference.pair`, `Z.g_pair`, `Z.Reference.second` | ZaBins, ZaBins, ZaBins, ZaGrid, ZaBins |
| Paired Gaussian bound and the first two factors | `Z.g_upper`, `Z.g_first`, `Z.g_second`, `Z.g_ordered` | ZaGrid |
| Comparing the two frequencies and summing the intervals | `Z.Reference.phase`, `Z.mass_diff` | ZaBins |
| Parity of corners and changes from the reference | `Z.corner_choice`, `Z.corner_norm`, `Z.Reference.distance`, `Z.doubled_counts` | ZbCorners, ZbCorners, ZcCounts, ZcCounts |
| Selection (e) | `Z.corners`, `Z.Reference.counts`, `Z.Reference.doubled` | ZbCorners, ZcCounts, ZaInner |
| Lemma 8.1: (8.1); (8.2) | `Z.baseFacts`, `Z.doubleFacts` | ZbFacts |
| Central moments and far integrals | `Z.Band.peak_tail`, `Z.Band.peak_half`, `Z.Band.concentration`, `Z.Band.radial`, `Z.Band.first` | ZbBand, ZbBand, ZbFirst, ZbFirst, ZbFirst |
| Sign kernel and perpendicular correlations | `gS_bounds`, `Z.sin_remainder`, `Z.Band.sign_point`, `Z.Band.sign_near`, `Z.Band.sign_mid`, `Z.Band.corr` | SignLin, ZbSign, ZbSign, ZbSign, ZbSign, ZbSign |
| Folded sign and product with one entry omitted | `Ex_sign_fold`, `sQ_eq`, `sQ_le`, `Z.Band.deleted` | Fold, SignLin, SignLin, ZbSign |
| Mass, shifted cosine and the absolute moment at zero | `Z.cos_slope`, `Z.Band.central_point`, `Z.Band.central_period`, `Z.Band.slice_formula`, `Z.Band.slice_cost`, `Z.Band.mass`, `Z.Band.tie` | ZbSlice |
| Second endpoint, pointwise estimates | `Z.Double.d_near`, `Z.Double.d_far`, `Z.Double.plain_point`, `Z.odd_cost`, `Z.Double.shift_near`, `Z.Double.shift_point` | ZbEndpoint |
| Endpoint distances, shifted cosine and exponent | `Z.Double.band`, `Z.Double.dpi_near`, `Z.cos_cost`, `Z.shift_exponent` | ZbBand, ZbEndpoint, ZbEndpoint, ZbEndpoint |
| Second endpoint, integrated estimates | `Z.Double.plain_integral`, `Z.Double.sign_point`, `Z.Double.sign_integral`, `Z.Double.shift_integral` | ZbReflect |
| (8.3) and the radial constants | `Z.scale_weight`, `Z.Base.corr_le`, `Z.necessary` | ZcSupport |
| Linear weight test, exclusion of zero perturbation and radial comparison | `X.weight_test`, `Z.nonzero_of_mass`, `Z.support_test` | XaTie, ZcSupport, ZcSupport |
| (8.4), and the pointwise inequality before it | `Z.radial_test`, `Z.support_scalar`, `Z.support_test` | ZcSupport |
| Lemma 8.2 (`Z.Transfers` is its first statement) | `Z.Inner.transfers`, `Z.Inner.mean` | ZcStein |
| (8.5); (8.6), with the number of entries 1 | `X.flip_id`, `X.flip_bound`, `X.Dense.step`, `Z.Inner.dense` | XbFlip, XbFlip, XbSteps, ZcGrid |
| Mass and tilted estimates on arbitrary levels | `X.E_one`, `X.E_exp`, `X.E_moments` | XbMoment |
| Stein kernel and endpoint averages | `X.tailJ_eq`, `X.F_abs`, `X.J_lip`, `X.smooth_error`, `X.stein_edge`, `Z.Base.edge_F`, `Z.Base.smooth_bound` | XbStein, XbStein, XbStein, XbStein, XbStein, ZcStein, ZcStein |
| (8.7), and the crossings | `X.stein_sum`, `Z.Base.cross_sum`, `Z.Base.jump_move` | XbDensity, ZcJump, ZcJump |
| Cube integration by parts and product rule | `X.Ex_df`, `X.Ex_by_parts`, `X.product_mean`, `X.smooth_pair`, `X.slope_pair`, `Z.Base.coeff_cube` | XbEdge, XbEdge, XbDensity, XbProduct, XbProduct, ZcJump |
| Variation, masks and density comparison | `X.grad_off`, `X.grad_on`, `Z.variation_abs`, `Z.Inner.mask_sum`, `Z.Base.density_exact`, `Z.Inner.transfer` | XbProduct, XbProduct, ZcStein, ZcStein, ZcStein, ZcStein |
| (8.8) and the ten intervals | `Z.reduce_inner`, `Z.reduce_row` | ZcGrid |
| Largest coefficient and the row conditions | `Z.Inner.max_fourth`, `Z.Inner.max_le`, `Z.Row`, `Z.gain` | ZcGrid |
| Section 8: the pair | `Z.find_pair`, `Z.pair_close`, `Z.project` | ZcPair |
| Pair projection and alignment on the original levels | `X.pair_projection`, `Z.scalar_align`, `Z.Projection.center_norm`, `Z.Projection.center_signed`, `Z.Projection.center_mass`, `Z.Projection.residual_ne` | XbPair, ZcAlign, ZcAlign, ZcAlign, ZcAlign, ZcClose |
| Section 8: the ties of the pair | `Z.Projection.align`, `Z.Projection.first`, `Z.Projection.second`, `Z.Projection.transverse` | ZcAlign, ZcClose, ZcClose, ZcClose |

## Large coefficients

| Statement | Lean | File |
|---|---|---|
| (9.1) | `weight_ge` | HeadMain |
| E\|S\| is at least every coefficient | `moment_ge` | HeadMain |
| (9.2) together with Proposition 9.1 | `list_moment` | HeadMain |
| (9.3) and the small fourth sum case | `unit_part_3000` | ZaLarge |
| Whole-list integral, regular-block replacement and phase comparison | `moment_list`, `tail_transfer'`, `Z.Head.regular_phase` | HeadMain, HeadTail, ZaWide |
| the case β > 10⁻¹⁴ | `Z.Head.intermediate`, `Z.Head.wide_moment` | ZaHead, ZaWide |
| regular-block phase bound from 105000 through 1.2·10⁸; the integral beyond | `Z.Head.phase_gap`, `Z.Head.far` | ZaHead, ZaWide |
| The tail estimate with its period and lower endpoint | `Z.Head.int_dpi`, `Z.Head.int_D`, `Z.Head.int_div_sq_le`, `Z.Head.tail_D` | ZaLongTail |
| Proposition 9.1 | `head_gain` | HeadGain |
| (9.4) | `one_gain` | HeadGain |
| Scaled single-coordinate integral and Gaussian term | `one_gain'`, `gauss_moment` | HeadGain |
| (9.5) | `int_smooth` | HeadSmooth |
| Monotonicity of the folded Gaussian and comparison of means | `fold_gauss_mono`, `int_cos_gauss` | HeadTheta, HeadSmooth |
| Poisson summation, the trigonometric comparison and smoothing | `fold_gauss`, `cos_diff_le`, `exp_bound`, `int_cos_smooth` | HeadTheta, HeadTheta, HeadTheta, HeadSmooth |
| (9.6); the bound for (n + κ/2) p_n | `poly_ineq`, `pm_gain` | HeadWallis |

## Reduction to bounded dimension

| Statement | Lean | File |
|---|---|---|
| Choice of the head | `R.peel`, `R.block`, `R.selection` | RPeel |
| A long head | `R.halve`, `R.drop_weight` | RPeel, RWeight |
| (10.2); (10.3) | `R.moment`, `R.subgradient` | RMoment |
| The component along the tail | `R.rad_diff`, `R.rad_far` | RMoment |
| The comparison of the two tails | `R.compare_blocks` | RReplace |
| Losses in squared norms and tie probability | `R.mass_compare`, `R.diff_point`, `R.mean_diff`, `R.tie_bound`, `R.rad_eq`, `R.compare_vec` | RWeight, RWeight, RMoment, RMoment, RMoment, RReplace |
| The additional small coefficient | `R.perturb`, `R.finite_gain` | RTie |
| Normalization, zero remainder and replacement by equal bits | `R.normalize`, `R.zero_gain`, `R.regular_gain`, `R.finite_blocks` | RTie, RGlue, RGlue, RGlue |
| Combining the two comparisons and bounding the discarded fourth powers | `R.glue`, `R.fourth` | RGlue, RBound |
| (10.1) and the final loss | `R.reduction`, `R.loss` | RBound |
| Derivative and difference-quotient estimates | `R.deriv_diff`, `R.moment_bounds` | RMoment |
| Projection for the constant tail and decomposition of the weight | `R.constant_exact`, `R.split_weight` | RReplace, RWeight |
| Norm bounds and averaging | `R.mass_le`, `R.jensen`, `Y.corr_bound` | RWeight, RWeight, YaShifts |

## Literature

The accounts of other authors’ results and their priority are bibliographic statements. The proofs in [lean/Half](lean/Half) use no such statement as an assumption. In particular, the numerical consequence discussed after the Ivanisvili–Xie inequality is the scalar implication `slice_deficit`, with the required lower bound proved independently in Lemma 4.1. [check.py](check.py) provides additional arithmetic and example checks.
