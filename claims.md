# Each statement of the paper and its Lean theorem

All names are in the namespace `Halfspace`, in the folder `lean/Half`. `check.py` tests that every name below exists in the file given. In Lean, `k0` is κ = √(2/π), `pm n` is p_n for real n, `Y.pn n` is p_n for even integers n. An index `none` stands for the constant k₀ or for the threshold. Displayed formulas inside a proof are not all listed.

## Theorems

| Statement | Lean | File |
|---|---|---|
| Theorem 1.1 | `flat_threshold` | YMain |
| Theorem 1.1: an example in which a third bit decides the ties of two | `flat_example` | YMain |
| Corollary 1.2; its hypothesis implies that of Theorem 1.1 | `flat_radius`, `Y.radius_agree` | YMain, YaRadius |
| (1.2) | `majority_even` | Examples |
| The remark after (1.4): the weight; the limit in q; the limit in n | `majority_on_ties`, `majority_on_ties_limit`, `majority_on_ties_excess` | RemarksTies |
| sgn(4x₁+3x₂+2x₃+2x₄+2x₅+x₆+x₇) has no ties and agrees with no majority | `uncovered_seven` | RemarksTies |
| Theorem 1.3 (i), (ii) | `regular_halfspaces_3000`, `regular_halfspaces_threshold_3000` | ZMain |
| Theorem 1.3: vectors that satisfy the hypotheses exist | `exists_regular` | Remarks |
| Theorem 1.4 | `large_coefficients_3000` | ZaLarge |
| Theorem 1.4: examples with at least m coefficients equal to 2σ, for some σ, and any threshold up to 2 | `exists_large_3000` | ZaLarge |
| Theorem 1.5, with (1.5) as `dimBound` | `bounded_dimension_reduction`, `dimBound` | RMain |

## Majority

| Statement | Lean | File |
|---|---|---|
| Section 2: removing ties, adding a bit, reflections | `Y.remove_ties`, `Y.affine`, `Y.homogeneous_flat` | YaAffine, YaAffine, YaTransport |
| Section 2: odd n | `majority_odd` | Examples |
| (1.3); reduction of Theorem 1.1 to Proposition 2.1 | `Y.weight_identity`, `Y.block_bound` | YaBlock |
| Proposition 2.1 (`Y.SliceBound` is its statement) | `Y.all_slices`, `Y.phase_round` | YaGlue, YdRound |
| Section 2: normalized forms | `Y.normalized_bound` | YaNorm |
| (2.1); (2.2) | `Y.pn_wallis`; `Rw_pm` | YaNorm, HeadWallis |
| Lemma 2.2: the pointwise inequality; the comparison of ρ and α | `Y.pair_point`, `Y.trial_order` | YbScalar |
| Lemma 3.1 | `Y.cube_bound` | YaCube |
| its parts (a), (b), (c) | `Y.cube_integral`, `Y.pair_moment`, `Y.pair_weight` | YaIntegral, YaPair, YaPair |
| (3.1), the inequality ≥ | `int_cos_rpow` | HeadTrig |
| Proposition 2.1 for n = 2, 4 | `Y.slice_two`, `Y.slice_four` | YaSmall |
| (4.1) | `Y.form_mixed` | YbCancel |
| (4.2) | `Y.op_form`, `Y.gamma_form`, `Y.op_sq`, `Y.op_abs` | YbWalk |
| (4.3) | `Y.third_raw` | YbThird |
| Lemma 4.1 (i), (ii), (iii) | `Y.form_second`, `Y.form_third`, `Y.form_lower`, `Y.form_fourth` | YbVariance, YbThird, YbMoments, YbFourth |
| Lemma 4.2, the four rows (in the last one with B = 0.20) | `Y.free_pair`, `Y.same_pair`, `Y.mixed_pair`, `Y.opposite_pair` | YbFree, YbSame, YbMixed, YbPairs |
| Lemma 4.2, last row: the exchange argument | `Y.swap_point`, `Y.swapped_bound` | YbExchange, YbAgree |
| Lemma 4.3 | `Y.inverse_moment`, `Y.phase_mean`, `Y.large_inverse`, `Y.SmallCase.scalar` | YbMoments, YcPhase, YcBounds, YcBounds |
| (4.4) | `Y.phase_point` | YcPhase |
| Section 5, steps 1 and 2 | `Y.SmallCase.free_trial`, `Y.SmallCase.same_trial`, `Y.SmallCase.mixed_trial`, `Y.at_most_one` | YcTrials, YcTrials, YcTrials, YcRadius |
| Section 5, step 3 and (5.1) | `Y.SmallCase.retain` | YcRetain |
| Lemma 5.1; the data | `FlatCert.sound`, `FlatCert.cert6`, `FlatCert.cert8`, `FlatCert.cert10` | YcSound, YcData6, YcData8, YcData10 |
| Proposition 2.1 for n = 6, 8, 10; for n ≥ 12 | `Y.slice_small`, `Y.slice_large` | YcSmall, YaLarge |
| Section 6, step 1: matchings | `Y.cos_bound`, `Y.second_cost`, `Y.exp_minorant`, `Y.mean_lt` | YdCosine, YdMoments, YdMean, YdMean |
| Section 6, step 1: the angle and (6.2) | `Y.shift_cost`, `Y.round_energy`, `Y.round_shift` | YdShift, YdRound, YdRound |
| Section 6, step 2 | `Y.residue_parity`, `Y.err_lower`, `Y.residue_small` | YaParity |
| Section 6, step 3 | `Y.length_bound`, `Y.length_slice`, `Y.length_two` | YaLength |
| Section 6, step 4 | `Y.pair_close` | YbClose |

## Small coefficients

| Statement | Lean | File |
|---|---|---|
| Proposition 7.1 (`Z.Goal` is its statement) | `Z.homogeneous`, `Z.locate` | ZMain, ZaAssembly |
| Theorem 1.3 from Proposition 7.1 | `Z.homogeneous_small`, `Z.threshold`, `Z.Q_gain` | ZaThreshold |
| Lemma 7.2 | `tail_transfer`, `X.mean_error` | HeadTail, XaThreshold |
| Lemma 7.3 | `Z.residual_gain` | ZcResidual |
| B > 0 implies D < 6.5 and an even integer vector | `Z.residual_small`, `Z.residual_even` | ZaWindow |
| γ is subadditive | `Z.gamma_sub` | ZaPeak |
| Lemma 7.4 | `Z.Normal.window`, `Z.Window.close`, `Z.Center.near`, `Z.Center.crude`, `Z.Center.sharp` | ZaWindow, ZaWindow, ZaPeak, ZaPeak, ZaPeak |
| (7.2) | `Z.Window.regular`, `Z.Window.sharp` | ZaIntegral |
| (7.3) | `Z.Window.rest` | ZaIntegral |
| Proposition 7.5 (`Z.Local` is its statement) | `Z.close`, `Z.even_inner`, `Z.odd_inner`, `Z.even_late`, `Z.doubled` | ZcClose, ZcClose, ZcSupport, ZcSupport, ZcSupport |
| From a contact to W(a) | `Z.Contact.finish`, `Z.abs_contact` | ZaContact |
| Selection (a), (b) | `Z.Normal.select`, `Z.Window.contact`, `Z.Late.finish` | ZaSelect, ZaSelect, ZaFourth |
| Selection (c) | `Z.reference_four`, `Z.reference_one`, `Z.Early.reference`, `Z.Reference.inner`, `Z.Reference.odd` | ZcReference, ZcReference, ZcReference, ZaInner, ZaInner |
| (7.5) | `Z.Reference.away` | ZaInner |
| Selection (d), with (7.6) in the proof of `Z.Reference.pair` | `Z.Reference.near`, `Z.Reference.bin`, `Z.Reference.pair`, `Z.g_pair`, `Z.Reference.second` | ZaBins, ZaBins, ZaBins, ZaGrid, ZaBins |
| Selection (e) | `Z.corners`, `Z.Reference.counts`, `Z.Reference.doubled` | ZbCorners, ZcCounts, ZaInner |
| Lemma 8.1: (8.1); (8.2) | `Z.baseFacts`, `Z.doubleFacts` | ZbFacts |
| (8.4), and the pointwise inequality before it | `Z.radial_test`, `Z.support_scalar`, `Z.support_test` | ZcSupport |
| Lemma 8.2 (`Z.Transfers` is its first statement) | `Z.Inner.transfers`, `Z.Inner.mean` | ZcStein |
| (8.5); (8.6), with the number of entries 1 | `X.flip_id`, `X.flip_bound`, `X.Dense.step`, `Z.Inner.dense` | XbFlip, XbFlip, XbSteps, ZcGrid |
| (8.7), and the crossings | `X.stein_sum`, `Z.Base.cross_sum`, `Z.Base.jump_move` | XbDensity, ZcJump, ZcJump |
| (8.8) and the ten intervals | `Z.reduce_inner`, `Z.reduce_row` | ZcGrid |
| Section 8: the pair | `Z.find_pair`, `Z.pair_close`, `Z.project` | ZcPair |
| Section 8: the ties of the pair | `Z.Projection.align`, `Z.Projection.first`, `Z.Projection.second`, `Z.Projection.transverse` | ZcAlign, ZcClose, ZcClose, ZcClose |

## Large coefficients

| Statement | Lean | File |
|---|---|---|
| (9.1) | `weight_ge` | HeadMain |
| E\|S\| is at least every coefficient | `moment_ge` | HeadMain |
| (9.2) together with Proposition 9.1 | `list_moment` | HeadMain |
| the case β > 10⁻¹⁴ | `Z.Head.intermediate`, `Z.Head.wide_moment` | ZaHead, ZaWide |
| no resonance of the regular part up to 1.2·10⁸; the integral beyond | `Z.Head.phase_gap`, `Z.Head.far` | ZaHead, ZaWide |
| Proposition 9.1 | `head_gain` | HeadGain |
| (9.4) | `one_gain` | HeadGain |
| (9.5) | `int_smooth` | HeadSmooth |
| the folded normal density decreases; the comparison of means | `fold_gauss_mono`, `int_cos_gauss` | HeadTheta, HeadSmooth |
| (9.6); the bound for (n + κ/2) p_n | `poly_ineq`, `pm_gain` | HeadWallis |

## Reduction to bounded dimension

| Statement | Lean | File |
|---|---|---|
| Choice of the head | `R.peel`, `R.block`, `R.selection` | RPeel |
| A long head | `R.halve`, `R.drop_weight` | RPeel, RWeight |
| (10.2); (10.3) | `R.moment`, `R.subgradient` | RMoment |
| The component along the tail | `R.rad_diff`, `R.rad_far` | RMoment |
| The comparison of the two tails | `R.compare_blocks` | RReplace |
| The additional small coefficient | `R.perturb`, `R.finite_gain` | RTie |
| (10.1) and its use | `R.glue`, `R.fourth`, `R.reduction`, `R.loss` | RGlue, RBound, RBound, RBound |

## Not formal

- All statements about the results of others, and the consequences that we draw from them.
- The size 1/(πn) of the deficit after (1.2), which follows from Wallis' product.
- The value 173/256 for the example of dimension 7: `check.py` computes it.
- "Which halfspaces are covered" and "The ideas of the proofs" in Section 1 describe the theorems and their proofs.
- Lemma 4.2, last row, for n < 12 or with the general B. Lean has n ≥ 12 and B = 0.20, which is what the proof uses.
- The inequality ≤ in (3.1), which is not used.
- That q p²_{q−1} decreases (after (1.4)).
