import Half.XInterface
import Half.XaSelect

/-! # Rounding at a minimum and stability of the fourth sum -/

namespace Halfspace.X
open Real Finset
variable {n : ℕ} {a w : Fin n → ℝ} {k : Fin n → ℤ} {r : ℝ}

/-- r is the time of a local minimum divided by π. -/
structure Rounded (a : Fin n → ℝ) (k : Fin n → ℤ) (w : Fin n → ℝ) (r : ℝ) : Prop where
  unit : ∑ i, a i ^ 2 = 1
  pos : ∀ i, 0 ≤ a i
  large : 10 ^ 7 ≤ r
  eqn : kr k + w = r • a
  orth : dot (kr k) w = -dot w w
  half : ∀ i, |w i| ≤ 1 / 2
  size : √(dot w w) ≤ 3.2
  norm : N k = r ^ 2 + dot w w

lemma rounding (ha : ∑ i, a i ^ 2 = 1) (ha0 : ∀ i, 0 ≤ a i)
    {A R t : ℝ} (hd : ∀ i, |a i| ≤ A) (hA : 0 < A) (hs : A ≤ 0.00013)
    (ht : 1 / A ≤ t) (hR : R ≤ 10) (hD : D a t ≤ R)
    (hb : √(∑ i, a i ^ 4) ≤ 1.61 / 10 ^ 8) :
    ∃ (k : Fin n → ℤ) (w : Fin n → ℝ) (r : ℝ), Rounded a k w r ∧ |π * r - t| ≤ 2 * R + 1 ∧ π * √(dot w w) ≤ R := by
  have hbig : 7000 ≤ 1 / A := by rw [le_div_iff₀ hA]; linarith
  have hR0 := (zero_le_D a t).trans hD
  have ht1 := first_resonance a ha hd ht (by nlinarith) hD
  have ht2 : 1 ≤ √(∑ i, a i ^ 4) * t := by
    have ht0 : 0 ≤ t := by linarith
    rw [← one_le_sq_iff₀ (by positivity), mul_pow, sq_sqrt (by positivity)]
    rwa [mul_comm]
  have ht3 : 6 * 10 ^ 7 ≤ t := by nlinarith
  obtain ⟨u, hu, hdu, ho⟩ := exists_min a ha hd hA hD (by linarith)
  set r := u / π
  have hur : π * r = u := by unfold r; field_simp
  have hlarge : 10 ^ 7 ≤ r := by
    unfold r
    rw [le_div_iff₀ pi_pos]
    linarith [(abs_le.mp hu).1, pi_lt_four]
  let k : Fin n → ℤ := fun i => round (u * a i / π)
  let w := r • a - kr k
  have he : kr k + w = r • a := by unfold w; abel
  have hw (i : Fin n) : π * w i = u * a i - π * round (u * a i / π) := by
    simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, kr, k]
    rw [mul_sub, ← mul_assoc, hur]
  have hw' : π • w = fun i => u * a i - π * round (u * a i / π) := funext hw
  have hlen : π * √(dot w w) = D a u := by
    have hsq : (π * √(dot w w)) ^ 2 = D a u ^ 2 := by
      rw [mul_pow, sq_sqrt (dot_self_nonneg _), dot_self_eq, mul_sum, D_sq_eq]
      exact sum_congr rfl fun i _ => by rw [← mul_pow, hw, dpi, sq_abs]
    exact (sq_eq_sq₀ (by positivity) (zero_le_D _ _)).mp hsq
  have hlen' := hlen.le.trans hdu
  have horth : dot (kr k) w = -dot w w := by
    rw [← hw', dot_smul_left] at ho
    have hwa : dot w a = 0 := (mul_eq_zero.mp ho).resolve_left pi_pos.ne'
    have hzero : dot w (kr k + w) = 0 := by rw [he, dot_smul_right, hwa, mul_zero]
    rw [dot_add_right, dot_comm w (kr k)] at hzero
    linarith
  refine ⟨k, w, r, ⟨ha, ha0, hlarge, he, horth, ?_, ?_, ?_⟩, by rwa [hur], hlen'⟩
  · intro i
    rw [show w i = u * a i / π - round (u * a i / π) by
      simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, kr, k, r]; ring]
    exact abs_sub_round _
  · nlinarith [pi_gt_d2, sqrt_nonneg (dot w w)]
  · have heq := dot_add_self (kr k) w
    rw [he, dot_smul_left, dot_smul_right, dot_self_eq a, ha, horth, dot_self_eq (kr k)] at heq
    unfold N
    linarith

lemma Rounded.big (h : Rounded a k w r) : 10 ^ 14 ≤ N k := by
  rw [h.norm]
  nlinarith [h.large, dot_self_nonneg w]

lemma Rounded.npos (h : Rounded a k w r) : 0 < N k := by linarith [h.big]

lemma Rounded.ww (h : Rounded a k w r) : dot w w ≤ 10.24 := by
  have := (sqrt_le_left (by norm_num)).mp h.size
  linarith

lemma Rounded.entry (h : Rounded a k w r) (i : Fin n) : kr k i + w i = r * a i :=
  congrFun h.eqn i

lemma Rounded.nonneg (h : Rounded a k w r) (i : Fin n) : 0 ≤ kr k i + w i := by
  rw [h.entry]
  exact mul_nonneg (by linarith [h.large]) (h.pos i)

lemma Rounded.nn (h : Rounded a k w r) (i : Fin n) : 0 ≤ k i := by
  by_contra! hneg
  have he : (k i : ℝ) ≤ -1 := by exact_mod_cast (show k i ≤ -1 by omega)
  have := h.nonneg i
  unfold kr at this
  linarith [(abs_le.mp (h.half i)).2]

lemma Rounded.z_bound (h : Rounded a k w r) : z k * r ≤ 1 := by
  rw [z, div_mul_eq_mul_div, div_le_one (sqrt_pos.mpr h.npos), one_mul]
  apply le_sqrt_of_sq_le
  rw [h.norm]
  linarith [dot_self_nonneg w]

lemma Rounded.coeff (h : Rounded a k w r) (i : Fin n) : z k * kr k i ≤ |a i| + z k / 2 := by
  have hz : 0 ≤ z k := by unfold z; positivity
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp (h.half i)).1 hz
  have h2 := mul_le_mul_of_nonneg_right h.z_bound (h.pos i)
  have h3 := congrArg (fun x => z k * x) (h.entry i)
  linarith [le_abs_self (a i)]

lemma quartic_shift (x y : ℝ) (hy : |y| ≤ 1 / 2) :
    (x + y) ^ 4 ≤ 1.01 * x ^ 4 + 16000000000 * y ^ 2 := by
  have hy2 := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at hy2
  rcases le_total |y| (0.002 * |x|) with h | h
  · have h1 : |x + y| ≤ 1.002 * |x| := by linarith [abs_add_le x y]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 4
    rw [mul_pow, ← abs_pow, ← abs_pow, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at h2
    linarith [sq_nonneg y, show 0 ≤ x ^ 4 by positivity]
  · have h1 : |x + y| ≤ 501 * |y| := by linarith [abs_add_le x y]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 4
    rw [mul_pow, ← abs_pow, ← abs_pow, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at h2
    linarith [mul_le_mul_of_nonneg_right hy2 (sq_nonneg y), sq_nonneg y, show 0 ≤ x ^ 4 by positivity]

lemma Rounded.fourth (h : Rounded a k w r) (hb' : ∑ i, a i ^ 4 ≤ 0.00001) :
    let β := ∑ i, a i ^ 4
    theta k ≤ 1.01 * (β * N k) + 0.002 ∧
    β * N k ≤ 1.01 * theta k + 0.003 := by
  intro β
  have hb : 0 ≤ β := sum_nonneg fun i _ => by positivity
  have hn := h.npos
  have h1 : (∑ i, kr k i ^ 4) ≤ 1.01 * (r ^ 4 * β) + 16000000000 * dot w w := by
    rw [dot_self_eq, show β = ∑ i, a i ^ 4 from rfl, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have hs := quartic_shift (r * a i) (-w i) (by rw [abs_neg]; exact h.half _)
    rw [show r * a i + -w i = kr k i by linarith [h.entry i], neg_sq, mul_pow] at hs
    exact hs
  have h2 : r ^ 4 * β ≤ 1.01 * (∑ i, kr k i ^ 4) + 16000000000 * dot w w := by
    rw [dot_self_eq, show β = ∑ i, a i ^ 4 from rfl, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_pow, ← h.entry]
    exact quartic_shift _ _ (h.half _)
  have hr : r ^ 2 ≤ N k := by rw [h.norm]; linarith [dot_self_nonneg w]
  have hd : N k ^ 2 - r ^ 4 ≤ 21 * N k := by
    have ha : N k - r ^ 2 ≤ 10.24 := by linarith [h.norm, h.ww]
    have hb1 : N k + r ^ 2 ≤ 2 * N k := by linarith
    nlinarith [mul_le_mul ha hb1 (by positivity) (by norm_num)]
  unfold theta
  constructor
  · rw [div_le_iff₀ hn]
    have hq := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hr 2) hb
    linarith [h.big, h.ww]
  · rw [← mul_div_assoc, ← sub_le_iff_le_add, le_div_iff₀ hn]
    have hq := mul_le_mul hd hb' hb (show 0 ≤ 21 * N k by positivity)
    linarith [h.big, h.ww]

lemma Rounded.mass_bound (h : Rounded a k w r) {B : ℝ}
    (hb : √(∑ i, a i ^ 4) ≤ 1.61 / 10 ^ 8) (ht : √(∑ i, a i ^ 4) * r ≤ B) :
    (∑ i, a i ^ 4) * N k ≤ B ^ 2 + 0.00001 := by
  have hr : 0 < r := by linarith [h.large]
  have h0 : 0 ≤ ∑ i, a i ^ 4 := sum_nonneg fun i _ => by positivity
  have hu := pow_le_pow_left₀ (by positivity) ht 2
  rw [mul_pow, sq_sqrt h0] at hu
  have h1 := (sqrt_le_left (by norm_num)).mp hb
  have h2 := mul_le_mul h1 h.ww (dot_self_nonneg w) (by positivity)
  rw [h.norm, mul_add]
  linarith

lemma Rounded.many (h : Rounded a k w r) (ht : theta k ≤ 3.5) :
    N k / 6 ≤ (ones k).card := by
  have hpt : ∀ i, 4 * kr k i ^ 2 ≤ kr k i ^ 4 + 3 * (if k i = 1 then (1 : ℝ) else 0) := by
    intro i
    by_cases hi : k i = 1
    · norm_num [kr, hi]
    rw [ite_eq_right hi, mul_zero, add_zero]
    have h0 := h.nn i
    rcases eq_or_ne (k i) 0 with hi0 | hi0
    · norm_num [kr, hi0]
    have h2 : 2 ≤ kr k i := by unfold kr; exact_mod_cast (show 2 ≤ k i by omega)
    have h3 : 4 ≤ kr k i ^ 2 := by nlinarith
    exact (mul_le_mul_of_nonneg_right h3 (sq_nonneg _)).trans_eq (by ring)
  have hh := sum_le_sum fun i (_ : i ∈ univ) => hpt i
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at hh
  rw [theta, div_le_iff₀ h.npos] at ht
  unfold N ones at *
  linarith

lemma Rounded.tiny (h : Rounded a k w r) (hm : N k / 6 ≤ (ones k).card)
    {j : Fin n} (hj : ∀ i, i ≠ j → |a i| ≤ 1 / 10 ^ 9) : z k ≤ 1.01 / 10 ^ 9 := by
  have hx : ∃ i ∈ (ones k).erase j, |w i| ≤ 0.005 := by
    by_contra! hh
    have hcount : (ones k).card ≤ ((ones k).erase j).card + 1 := by
      by_cases h0 : j ∈ ones k
      · rw [card_erase_of_mem h0]; omega
      · rw [erase_eq_of_notMem h0]; omega
    have hc : ((ones k).card : ℝ) ≤ ((ones k).erase j).card + (1 : ℝ) := by exact_mod_cast hcount
    have hw : ∑ _i ∈ (ones k).erase j, (0.005 : ℝ) ^ 2 ≤ dot w w := by
      rw [dot_self_eq]
      refine le_trans (sum_le_sum fun i hi => ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg (w i)))
      rw [← sq_abs (w i)]
      exact pow_le_pow_left₀ (by norm_num) (hh i hi).le 2
    rw [sum_const, nsmul_eq_mul] at hw
    linarith [h.big, h.ww]
  obtain ⟨i, hi, hwi⟩ := hx
  have h1 : kr k i = 1 := by
    have := (mem_filter.mp (mem_erase.mp hi).2).2
    simp [kr, this]
  have h2 : 0.995 ≤ r * a i := by linarith [h.entry i, (abs_le.mp hwi).1]
  have hz : 0 ≤ z k := by unfold z; positivity
  have h3 := mul_le_mul_of_nonneg_left h2 hz
  have h4 := mul_le_mul_of_nonneg_right h.z_bound (h.pos i)
  linarith [hj i (mem_erase.mp hi).1, le_abs_self (a i)]

end Halfspace.X
