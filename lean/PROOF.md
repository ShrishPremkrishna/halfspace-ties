# Guide to the Lean proofs

Start with [the theorem statements and verification instructions](README.md). Linked module names refer to files in the [Half](Half) directory. Names without a namespace are relative to `Halfspace`.

- [Strict majority agreement](#strict-majority-agreement)
- [Two remarks on ties](#two-remarks-on-ties)
- [Regular halfspaces](#regular-halfspaces)
- [Large coefficients](#large-coefficients)
- [Reduction to bounded dimension](#reduction-to-bounded-dimension)

## The cube and the weight

In [Defs](Half/Defs.lean), a point of `Cube n` assigns a Boolean to each coordinate. The map `sg` gives $+1$ for true and $-1$ for false. Write $S=a\cdot x-s$ for the shifted linear form and $E$ for the uniform mean `Ex`. The affine theorems take $f$ to be the sign of $S$ away from zero and a fixed value in $\{-1,1\}$ on ties. They bound

$$
(Ef)^2+\sum_i (E[f x_i])^2 .
$$

For a homogeneous tie-free form the mean vanishes by symmetry. The definition `W` sums the squared degree-one coefficients using `Real.sign`, which gives zero at zero. This convention matters when a proof uses a homogeneous form with ties as an intermediate step. Throughout, $\kappa=\sqrt{2/\pi}$ is `k0`.

## Strict majority agreement

[YMain](Half/YMain.lean) proves `flat_threshold`. Let $K=u+\sum_i k_i x_i$ with entries in $\{-1,0,1\}$, at least one nonzero. Here $u$ is `k none`. The hypothesis requires $f=\operatorname{sign} K$ whenever $K\ne0$. No condition on $f$ is imposed by the reference majority when $K=0$.

**Passing to a block.** [YaAffine](Half/YaAffine.lean) shifts the threshold within the finite gap between margins, preserving the chosen tie sign. It adds a coordinate for the constant. [YaTransport](Half/YaTransport.lean) permutes and reflects the cube to put the selected signs first. An odd block leaves no ties, so [YaBlock](Half/YaBlock.lean) uses the odd majority estimate of [Examples](Half/Examples.lean). For an even block of size $n$, `Y.weight_identity` gives

$$
W=p_n^2(n+w),\qquad p_n=2^{-n}\binom{n}{n/2}.
$$

Here $w$ sums the squares of the correlations on the balanced slice times the remaining free cube. [YSlice](Half/YSlice.lean) defines the averages and correlations. [YaMean](Half/YaMean.lean), [YaLinear](Half/YaLinear.lean) and [YaPerm](Half/YaPerm.lean) prove the averaging, projection and permutation identities. [YaNorm](Half/YaNorm.lean) centers the selected coefficients and bounds the central binomial mass. The goal on the slice is $p_n^2(n+w)>2/\pi$.

**Small even blocks.**

- [YaIntegral](Half/YaIntegral.lean), [YaPair](Half/YaPair.lean) and [YaCube](Half/YaCube.lean) give $W\ge 0.74^2$ for tie-free homogeneous forms on the free cube. They use a one-coordinate integral bound, merge two coefficients when signs cancel and test in two directions in the remaining range.
- [YaShifts](Half/YaShifts.lean), [YaEnumerate](Half/YaEnumerate.lean) and [YaSmall](Half/YaSmall.lean) handle sizes two and four. At four, the balanced slice consists of three complementary pairs. Tests with two extra signs compare the free correlation vectors at their different shifts.
- For sizes six, eight and ten, [YbVariance](Half/YbVariance.lean) and [YbMoments](Half/YbMoments.lean) supply the covariance and moment estimates. [YcPhase](Half/YcPhase.lean), [YcBounds](Half/YcBounds.lean) and [YcRadius](Half/YcRadius.lean) restrict the possible rounded vectors. [YcRetain](Half/YcRetain.lean) and [YcSort](Half/YcSort.lean) reduce them to a finite list. [YcCheck](Half/YcCheck.lean) defines the certificate tests and [YcMatrix](Half/YcMatrix.lean) proves the quadratic bound from a successful test. [YcSound](Half/YcSound.lean) applies this to the data in [YcData6](Half/YcData6.lean), [YcData8](Half/YcData8.lean) and [YcData10](Half/YcData10.lean). [YcSmall](Half/YcSmall.lean) finishes the three sizes.

**Even blocks of size at least twelve.** Assuming the slice bound fails, [YdEdges](Half/YdEdges.lean), [YdMean](Half/YdMean.lean), [YdMoments](Half/YdMoments.lean) and [YdCosine](Half/YdCosine.lean) use perfect matchings to estimate the first two moments of a sum of squared sines. [YdShift](Half/YdShift.lean) and [YdRound](Half/YdRound.lean) turn the phase estimate into a rounding with squared error below $1/16$. [YaParity](Half/YaParity.lean) excludes odd total parity and improves the error estimate using the fourth moment. After recentering the selected integer entries in [YaInteger](Half/YaInteger.lean), [YaLength](Half/YaLength.lean) forces squared integer length two. [YbExtract](Half/YbExtract.lean) identifies the resulting pair. [YbClose](Half/YbClose.lean) rules it out using the pair estimates in [YbPairs](Half/YbPairs.lean), [YbSame](Half/YbSame.lean), [YbMixed](Half/YbMixed.lean) and [YbFree](Half/YbFree.lean). [YaLarge](Half/YaLarge.lean) concludes the contradiction and [YaGlue](Half/YaGlue.lean) combines all even sizes.

The corollary `flat_radius` uses the smallest nonzero majority margin, two for even size and one for odd size. [YaRadius](Half/YaRadius.lean) permits perturbations on both selected and free coordinates. In `flat_example` the first two signs decide when they agree and a third sign resolves their ties.

## Two remarks on ties

[RemarksTies](Half/RemarksTies.lean) defines `tieProb` by counting strings with exactly $\lfloor n/2\rfloor$ positive signs and dividing by the cube cardinality. It proves that this agrees with `Y.pn`. In the following majority formulas $p_n=\mathrm{tieProb}(n)$ for even $n$, including $p_0=1$.

**Central mass and deficit.** [RemarksText](Half/RemarksText.lean) uses reflection to prove `homogeneous_mean_zero`, so the homogeneous weight is also the affine weight for the sign with value zero on ties. The theorems `odd_majority_weight`, `odd_majority_limit` and `odd_majority_decreasing` show that $(2j+1)p_{2j}^2$ decreases strictly to $2/\pi$. The even case is `even_majority_weight`. Using the limit in `majority_on_ties_excess` below, `even_majority_deficit` gives $n(2/\pi-np_n^2)\to1/\pi$ over positive even integers.

For even $n\ge2$, the squared slice target $2/(\pi p_n^2)-n$ is strictly between $1/2$ and $0.55$ and tends to $1/2$ by `tie_gap_bounds` and `tie_gap_limit`. The proof uses the upper Wallis bound on the central mass and the recurrence estimate `Y.pn_wallis`, checking $n=2$ separately. For $w\ge(1-(n-1)^{-2})/2$, `slice_deficit` gives $p_n^2(n+w)\ge2/\pi-1/n^2$. This separates the numerical implication from the lower bound `Y.form_lower` proved in [YbMoments](Half/YbMoments.lean).

**A second majority.** In `majority_on_ties`, the first $n$ coefficients are one, with $n\ge2$ even. The last $q$ coefficients equal $1/(q+1)$, with $q$ odd. Their sum against the signs has absolute value strictly between zero and one. The whole form is tie-free and the second block decides exactly when the first sum is zero. On that slice its sign has mean zero, and each free coordinate has correlation $p_{q-1}$ by `coef_odd` in [Examples](Half/Examples.lean). The block identity therefore gives

$$
W=p_n^2(n+q p_{q-1}^2).
$$

For $q=2j+1$, `majority_on_ties_limit` uses `tie_lim` to obtain the limit $p_n^2(n+2/\pi)$. For even $n$, `tie_upper` and `tie_lower` give

$$
0\le n\left(2/\pi-(n+1/2)p_n^2\right)\le p_n^2 .
$$

Since $p_n^2\to0$ and $np_n^2\to2/\pi$, `majority_on_ties_excess` gives the second limit

$$
n\left(p_n^2(n+2/\pi)-2/\pi\right)\longrightarrow
(2/\pi)(2/\pi-1/2),\qquad n=2j\to\infty .
$$

**A seven-bit example.** In `uncovered_seven`, the weights $(4,3,2,2,2,1,1)$ have odd sum, so there are no ties. Write a proposed signed majority as a constant $u$ and coefficients $a,b,c,d,e,f,g$. At any point where the seven-bit form equals one, agreement at that point and its antipode would bound the linear part of the majority below by $|u|$.

Thirteen such points suffice. Pairing their inequalities gives $0\le f,g\le\min(c,d,e)$ and $c+d+e\le a+b\le2$, forcing $f=g=0$. Three tests with just one positive middle sign give $c+d+e\le3(a-b)$. The test with both heavy signs negative gives $a+b\le c+d+e$. Thus $2b\le a\le1$. As $b\ge\max(c,d,e)$, all four of $b,c,d,e$ vanish, and the remaining inequalities give $a=u=0$. This excludes every nonzero reference majority, even with a constant sign.

For the same example, `seven_weight` in [RemarksText](Half/RemarksText.lean) computes the seven correlations as $(72,48,32,32,32,16,16)/128$. The recursion `signedSum` branches on one bit at a time. The induction `signedSum_spec` identifies the integer numerator with the corresponding cube expectation after division by the cardinality. Lean evaluates the seven numerators in the kernel and sums their squares to obtain $173/256>2/\pi$.

The coordinate caps also imply dimension bounds. Summing squares in `regular_dimension` gives $n\ge3000^2$. Summing over the regular sublist in `large_dimension` gives $n+1\ge45000000^2$. Thus neither size hypothesis applies to the seven-bit representation.

## Regular halfspaces

For a unit normal $a$, write $\beta=\sum_i a_i^4$. `regular_halfspaces_3000` and `regular_halfspaces_threshold_3000` in [ZMain](Half/ZMain.lean) give a homogeneous gain $10^{-7}\beta$ for a tie-free form and the affine bound $2/\pi$ for arbitrary thresholds and either tie sign when $\max_i |a_i|\le 1/3000$.

### Analytic ingredients

[Moment](Half/Moment.lean) expresses the absolute moment by integrating the characteristic function. [Dist](Half/Dist.lean) bounds the product of cosines by $\exp(-D(a,t)^2/2)$, where $D(a,t)$ is the distance of $ta$ to $\pi\mathbb Z^n$. [Tail](Half/Tail.lean) controls integrated bounds by averaging over periods. [QFun](Half/QFun.lean) treats the shifted Gaussian absolute moment, and [Threshold](Half/Threshold.lean) relates the affine weight to the weight obtained by adjoining the threshold as a coefficient.

`regular_halfspaces` in [Main](Half/Main.lean) and `regular_halfspaces_threshold` in [Threshold](Half/Threshold.lean) prove regularity with unspecified positive constants. The subsequence argument in [Resonance](Half/Resonance.lean) and [Lattice](Half/Lattice.lean) separates a far case handled in [CaseA](Half/CaseA.lean) from a lattice case. [FirstMoment](Half/FirstMoment.lean), [SignLin](Half/SignLin.lean) and [SliceMoment](Half/SliceMoment.lean) give the asymptotic estimates. [Excess](Half/Excess.lean), [CaseI](Half/CaseI.lean), [CaseII](Half/CaseII.lean) and [Finish](Half/Finish.lean) analyze the possible small excess and complete the lattice case. [Remarks](Half/Remarks.lean) gives examples satisfying the regularity hypotheses.

### The cutoff $10^{-9}$

[XMain](Half/XMain.lean) proves `regular_halfspaces_explicit` and `regular_halfspaces_threshold_explicit`. The reduction to bounded dimension uses the homogeneous theorem. At cutoff $10^{-9}$ its gain is $10^{-7}\beta$. Several of its estimates also enter the proof at $1/3000$.

- [XaTail](Half/XaTail.lean), [XaWindow](Half/XaWindow.lean) and [XaSelect](Half/XaSelect.lean) bound the far integral or select a near return to the lattice. [XaRound](Half/XaRound.lean) compares the fourth sums before and after rounding. [XaProfile](Half/XaProfile.lean) verifies the hypotheses in [XInterface](Half/XInterface.lean).
- [XaPeak](Half/XaPeak.lean), [XaConcentration](Half/XaConcentration.lean), [XaFirst](Half/XaFirst.lean), [XaSign](Half/XaSign.lean) and [XaCentral](Half/XaCentral.lean) control the first moment, signed linear tests and mass at zero. [XbSteps](Half/XbSteps.lean), [XbFlip](Half/XbFlip.lean) and [XbJump](Half/XbJump.lean) compare adjacent levels. [XbStein](Half/XbStein.lean), [XbDensity](Half/XbDensity.lean) and [XbHinge](Half/XbHinge.lean) transfer tests from the free cube. [XbPair](Half/XbPair.lean), [XbRound](Half/XbRound.lean), [XbHalf](Half/XbHalf.lean) and [XbTie](Half/XbTie.lean) analyze pairs, half-integer perturbations and ties.
- [XaExcess](Half/XaExcess.lean) projects onto the integer vector and its orthogonal perturbation. [XaTie](Half/XaTie.lean), [XaProject](Half/XaProject.lean), [XaShift](Half/XaShift.lean) and [XaEarly](Half/XaEarly.lean) settle the early case. [XaAssembly](Half/XaAssembly.lean) combines the alternatives. [XaThreshold](Half/XaThreshold.lean) splits at threshold magnitude $1/8000$ using the normalized Gaussian mean on the large side and an extra coefficient on the small side.

### The cutoff $1/3000$

[ZInterface](Half/ZInterface.lean) separates the analytic estimates from the geometric argument. A profile is a nonnegative integer vector $k$ with $N=\sum_i k_i^2>0$. Write $z=1/\sqrt N$, $d=z\max_i k_i$, $\theta=\sum_i k_i^4/N$ and $K=k\cdot x$. The normalized zero-level average is $E_0 B=E[1_{K=0} B]/(\kappa z)$.

[ZbFacts](Half/ZbFacts.lean) gives estimates on $E|K|$, signed correlations in directions perpendicular to $k$ and absolute moments on the zero level. [ZcClose](Half/ZcClose.lean) turns these into four conclusions of the form `Win k R`. For $b\perp k$ with $|b|\le R$ and no ties for $k+b$, each concludes

$$
N\left(W(k+b)/\kappa^2-1\right)\ge 10^{-5}.
$$

| Profile | Hypothesis in Lean | Radius |
|---|---|---:|
| Early, even sum | `Inner k 0 d` | 0.821 |
| Early, odd sum | `Inner k 1 d` | 0.301 |
| Late, even sum | `Base k 0 d` and $\theta\ge3.1$ | 0.411 |
| Doubled, even sum | `Double k d` | 0.581 |

[ZaAssembly](Half/ZaAssembly.lean) proves `Z.locate`, which deduces the desired homogeneous estimate from these four cases. Its input normal may have one coefficient of magnitude up to $0.074$, with all others bounded by $1/3000$ and $\beta\le0.000031$. [ZaThreshold](Half/ZaThreshold.lean) uses this allowance to adjoin a small threshold. For larger thresholds it uses monotonicity of the normalized shifted Gaussian mean and a lower bound at $0.074$. A shift smaller than every nonzero margin resolves ties with the required sign.

#### Locating a profile

1. **Keep the sign of the cosine product.** [ZaTail](Half/ZaTail.lean) bounds the integrated exponential with exponent $-D^2/8$ in terms of the largest coefficient $A$ in absolute value. [ZaWindow](Half/ZaWindow.lean) and [ZcResidual](Half/ZcResidual.lean) set $T=\max(3000,1/A)$. On $(1/A,T]$ all ordinary phases have magnitude at most one. The first moment bound suffices if the following residual integrates to at most $0.103\beta$ over $(T,\infty)$. Otherwise the proof finds a lattice profile.

   $$
   B(t)=\frac{\prod_i\cos(t a_i)-\exp(-D(a,t)^2/8)/2700000}{t^2}.
   $$

   If $B(t)>0$, then $D(a,t)\le6.5$ and the nearest integer vector to $ta/\pi$ has even sum. This parity information will also apply to differences of two such vectors.
2. **Bound one interval.** [ZaWindow](Half/ZaWindow.lean) chooses the first $U\ge T$ with $D(a,U)\le13$, or uses a fallback with $U^2\beta\ge49$. In either case $U\ge9400$. In a half-open interval of length $U$ the points with positive residual have diameter at most 14. Starting from one such point, [ZaPeak](Half/ZaPeak.lean) keeps the ordinary coordinates whose initial phase distances are at most $0.75$. For times within 14 of the chosen point, the stable coordinates keep the same nearest multiples of $\pi$. Orthogonal projection on these coordinates gives a center $s$. Let $\gamma(s)$ denote the distance from $sa$ to the even-sum lattice scaled by $\pi$. If $0\le\epsilon\le1$ and $a_e^2+10^{-5}\le\epsilon^2$, then on the positive points

   $$
   D(a,t)^2\ge(1-\epsilon)\big((t-s)^2+\gamma(s)^2\big).
   $$

   Orthogonality leaves only the discarded coordinates in the cross term. [ZaIntegral](Half/ZaIntegral.lean) integrates the Gaussian bounds and sums subsequent intervals by telescoping.
3. **Late return.** [ZaSelect](Half/ZaSelect.lean) settles the fallback with the integral bound. If $U^2\beta>3.3\pi^2$ and the integral is too large, it finds an even-sum lattice point within distance $1.25$ of $ta$ for some $t\in[U,1.45U]$. [ZaFourth](Half/ZaFourth.lean) verifies the separation and moment hypotheses for the late profile.
4. **Early return.** For $U^2\beta\le3.3\pi^2$, [ZcReference](Half/ZcReference.lean) counts the entries equal to one in the nearest integer vector to $Ua/\pi$. It uses $3.98x^2\le x^4+3\,1_{j=1}+800(x-j)^2$ for $x\ge0$ and integral $j$. The estimate $0.9986x^2-720(x-j)^2\le x^4$ gives $U^2\beta\ge0.997\pi^2$. By [ZaInner](Half/ZaInner.lean), an even-sum contact within $0.82\pi$ at a frequency within 1000 of $U$ suffices.
5. **Adjacent peaks.** Using the entries equal to one, [ZaBins](Half/ZaBins.lean) locates the first ten groups of positive points within $46j$ of $jU$, and their centers within $46j+7$. Empty intervals can use the point $jU$ as center. In the absence of the preceding contact, the first center and the differences of consecutive centers have even-lattice distance at least $0.82\pi$. By the triangle inequality each adjacent pair of distances has sum at least $0.82\pi$. [ZaGrid](Half/ZaGrid.lean) then gives $g(x)+g(y)\le1.07$ for $g(x)=e^{-0.48x^2}$. The proof checks thirteen intervals with $e^u\ge(1+u/128)^{128}$ for $u\ge0$. If the second distance is at least $0.58\pi$, the first ten intervals contribute at most $0.76/U^2$ and the remaining tail at most $0.252/U^2$. This proves the integral bound.
6. **Halve the second contact.** Otherwise there is an even-sum contact within $0.58\pi$ near $2U$. With fewer than four odd entries there are either zero or two. In the two-entry case [ZbCorners](Half/ZbCorners.lean) chooses two opposite integral roundings of even sum and uses their mean squared distance to bound the closer one. With at least four odd entries, [ZcCounts](Half/ZcCounts.lean) bounds the squared distance from twice the reference integer vector by 1764. This gives enough twos and a lower fourth moment for the doubled profile. [ZaInner](Half/ZaInner.lean) supplies the upper bounds.
7. **Convert the contact to a test.** [ZaContact](Half/ZaContact.lean) takes absolute values of the integer entries after the signed difference and parity tests. For $q=k\cdot a$, take $b=(N/q)a-k$. Then $b\perp k$ and $|b|^2=N(N-q^2)/q^2$. [ZaFourth](Half/ZaFourth.lean) compares fourth moments using $0.98y^4\le x^4+200y^2(x-y)^2$ in both directions. Since $N\beta\le16$ in every case, the local gain implies the required gain $10^{-7}\beta$.

#### Verifying the local estimates

[ZbBand](Half/ZbBand.lean) controls the central frequency range and the integrals outside it. [ZbFirst](Half/ZbFirst.lean), [ZbSign](Half/ZbSign.lean) and [ZbSlice](Half/ZbSlice.lean) estimate the folded first moment, the signed correlations and the absolute moment on the zero level. [ZbEndpoint](Half/ZbEndpoint.lean) and [ZbReflect](Half/ZbReflect.lean) handle the second endpoint for doubled profiles. In the shifted cosine product, four odd entries contribute terms $2b_i^2$ from $2|b_i|\le2b_i^2+1/2$. These cancel the dependence on the selected shift in the estimate for the remaining product.

[ZcSupport](Half/ZcSupport.lean) proves the direct tests for the odd, late and doubled profiles. For the early even profile, failure of the bound would give an upper bound on the absolute moment on the zero slice. [ZcJump](Half/ZcJump.lean) counts $2j+1$ steps per pair of crossing levels, hence $m^2$ steps in total at weight $m$. [ZcStein](Half/ZcStein.lean) keeps the free absolute mean in the variation term. [ZcGrid](Half/ZcGrid.lean) checks ten ranges of $\theta-1$ by exact arithmetic. Using the free-cube estimate from [YaCube](Half/YaCube.lean), [ZcPair](Half/ZcPair.lean) finds a nearby pair and projects it perpendicular to $k$. [ZcAlign](Half/ZcAlign.lean) proves the sign comparison on every even level. [ZcClose](Half/ZcClose.lean) tests the remaining perpendicular direction.

## Large coefficients

[ZaLarge](Half/ZaLarge.lean) proves `large_coefficients_3000`. Include the threshold in the coefficient list $v$, with `v none = -s` and `v (some i) = a i`. The subvector indexed by $T$ has norm $\sigma>0$ and entries bounded in absolute value by $\sigma/45000000$. Every entry outside $T$ has magnitude at most $2\sigma$. The threshold can belong to either group.

Rescale to $\sigma=1$. Put $V=\sum_i v_i^2$, $R=\sqrt V$, $q=\sum_{i\in T}v_i^4$ and $b=\sum_{i\notin T}v_i^4/V^2$. Since $fS=|S|$ even at a tie, `weight_ge` in [HeadMain](Half/HeadMain.lean) bounds the squared absolute moment by $V$ times the affine weight. A weight below $2/\pi$ therefore forces $E|S|<\kappa R$. The inequality `moment_ge` bounds the magnitude of every entry by this moment, giving $1.57v_i^2\le V$.

### Replacing the regular part by a Gaussian

- [HeadTail](Half/HeadTail.lean) bounds the integral of the absolute difference of the regular cosine product and $e^{-t^2/2}$ against $dt/t^2$ by $12q$. The resulting error in the moment is at most $8q$.
- [HeadFold](Half/HeadFold.lean) folds the line into a period and proves the needed direction of the partial fraction inequality for $1/\sin^2 x$. For real $n>1$, write $p(n)$ for the mean of $|\cos x|^n$ over a period. [HeadTrig](Half/HeadTrig.lean) gives the lower bound $n p(n)$ for the scaled integral of $(1-|\cos x|^n)/x^2$. [HeadTheta](Half/HeadTheta.lean) proves monotonicity of the folded Gaussian. [HeadSmooth](Half/HeadSmooth.lean) uses Chebyshev's integral inequality and integrates in the scale parameter to obtain

  $$
  \frac{2}{\pi}\int_0^\infty \frac{1-e^{-x^2/8}|\cos x|^n}{x^2}\,dx
  \ge (n+\kappa/2)p(n).
  $$

- [HeadWallis](Half/HeadWallis.lean) bounds the right side for $n\ge1.32$ by a recurrence and Wallis' product. [HeadGain](Half/HeadGain.lean) first interpolates the one-coordinate bound by weighted arithmetic and geometric means, then uses weights proportional to the squared coefficients on the complement of $T$. Combining these steps, `list_moment` in [HeadMain](Half/HeadMain.lean) gives

  $$
  E|S|\ge\kappa R(1+0.00008b)-8q .
  $$

[HeadMain](Half/HeadMain.lean) uses an unspecified regularity constant for `large_coefficients`. [HeadExplicit](Half/HeadExplicit.lean) uses the cutoff $10^{-9}$ to obtain `large_coefficients_explicit` with regular-part bound $10^{-21}\sigma$. The constructions in [HeadRemarks](Half/HeadRemarks.lean), [HeadExplicit](Half/HeadExplicit.lean) and [ZaLarge](Half/ZaLarge.lean) permit arbitrarily many coefficients of size $2\sigma$.

### The regular-part cutoff $1/45000000$

The moment inequalities force $Rb\le6.3\cdot10^{-11}$ since $q\le(1/45000000)^2$. If $b\le10^{-14}$, every squared entry is at most $10^{-7}V$. Removing the threshold leaves squared norm at least $0.9V$, so the normalized variable vector satisfies the hypotheses of `regular_halfspaces_threshold_3000`.

Otherwise $1\le R\le7000$. Normalize the whole list by $R$ to obtain a unit vector $w$. Its fourth sum $B=b+q/V^2$ lies between $10^{-14}$ and $7\cdot10^{-11}$, so $\max_i|w_i|\le0.003$. The product of cosines is small over a long interval.

- For $1/0.003\le t\le105000$, a distance below 15 would force $1\le t^2 B$ by `first_resonance` in [CaseA](Half/CaseA.lean), whereas $105000^2B\le0.77175$.
- Up to $L=120000000$, starting at $105000$, the original frequency $u=t/R$ lies between 15 and $L$. For a regular entry $x$, both $u|x|$ and $\pi-u|x|$ are at least $15|x|$. Thus $D(w,t)\ge15$ by `phase_gap` in [ZaHead](Half/ZaHead.lean).
- Beyond $L$, [ZaLongTail](Half/ZaLongTail.lean) keeps the period $\pi/|w_i|$ for each nonzero entry and the interval length in the integration by parts. The tail is at most $\sqrt{2\pi}(L^{-2}+\sqrt B/(3L))\le0.09B$ because $L\sqrt B\ge12$.

`wide_moment` in [ZaWide](Half/ZaWide.lean) combines these estimates with the signed integral bound from [ZcResidual](Half/ZcResidual.lean). It gives a normalized absolute moment at least $\kappa$. The identity `mean_cons` in [Threshold](Half/Threshold.lean) returns the shifted moment on the original cube, contradicting the assumed deficit.

## Reduction to bounded dimension

[RMain](Half/RMain.lean) proves the conditional theorem `bounded_dimension_reduction`. For $c>0$ put $q=\lceil1/c\rceil$, $r=10^{40}(q+1)$ and

$$
\mathrm{dimBound}(q)=16r^{20}+r^8+1 .
$$

Assume a gain of $c\sum_i a_i^4$ over $2/\pi$ for tie-free homogeneous unit forms through this dimension. The conclusion gives the gain with $\min(c/2,10^{-7})$ in all dimensions, together with the affine weight bound for every threshold and either fixed tie sign. The proof uses at most $16r^{20}$ retained coordinates, $r^8$ replacement signs and one sign for ties.

1. **Peel large entries.** In [RPeel](Half/RPeel.lean), let $E$ be the remaining squared norm. Move a coordinate to the retained set whenever its square exceeds $E/r^8$. After $K=16r^{18}$ such moves the next squared norm $E'$ satisfies $KE'\le r^8 E$.
2. **Drop a negligible remainder.** The first sign moved in a completed block has coefficient magnitude greater than $4r\sqrt{E'}$ and at most $\sqrt E$. Flipping it sends the event $|a\cdot x|\le4r\sqrt{E'}$ disjointly into $|a\cdot x|\le4r\sqrt E$. This at least halves the small-margin probability for the original form. After $r^2$ blocks it is at most $1/r^2$. [RWeight](Half/RWeight.lean) uses a pointwise square bound and Cauchy–Schwarz to bound the loss from dropping the remainder by $14/r$.
3. **Replace a regular remainder.** If peeling stops earlier at a nonzero remainder, normalize it and compare with $r^8$ equal signs of unit total norm. In [RMoment](Half/RMoment.lean), both shifted absolute moments differ from the Gaussian mean by at most $3/r^4$. Differences with step $1/r^2$ control mean signs within $7/r^2$ of the Gaussian derivative. Cauchy–Schwarz gives a one-sided comparison of the squared norms of the head correlations. By symmetry the projection along the replacement vector captures all its correlations. [RReplace](Half/RReplace.lean) bounds the respective costs by $28/r$ for the retained coefficients, $40/r$ for the projection and $14/r$ for ties.
4. **Account for ties and losses.** [RTie](Half/RTie.lean) adds a small sign, normalizes, applies the finite hypothesis and passes to the limit. The added weight tends to zero. For every sufficiently small positive weight the new bit's Fourier coefficient equals the tie probability. [RGlue](Half/RGlue.lean) combines the two comparisons. In [RBound](Half/RBound.lean) the discarded fourth powers total at most $1/r$. If all coefficients have magnitude at most $10^{-9}$, `regular_halfspaces_explicit` applies directly. Otherwise the fourth sum exceeds $10^{-36}$ and $(82+c)/r\le(c/2)10^{-36}$ absorbs the loss.
5. **Return to affine forms.** [RMain](Half/RMain.lean) uses `Y.remove_ties` to move the threshold, adjoins it as a coefficient using `W_cons`, normalizes and applies the homogeneous conclusion.

The logical distinction between a specified bound and an existential one is formalized in `unspecified_dimension` in [RemarksText](Half/RemarksText.lean). If the full homogeneous gain fails somewhere, the dimension of a counterexample makes the finite hypothesis false. Otherwise normalization and adjoining the threshold give the conclusion directly.
