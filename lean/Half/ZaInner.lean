import Half.ZaFourth
import Half.ZaBins

/-! # The ordinary profile near the first return, and the doubled profile -/

namespace Halfspace.Z
open Real Finset X
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {k : Fin n → ℤ} {e : Fin n} {r ρ U : ℝ}

lemma inner_gap (hN : 0 < N k) (hm : N k / 8 ≤ (ones k).card)
    (hd : ∀ i, z k * kr k i ≤ 0.026) : Gap k := by
  rintro u hu ⟨i, hi⟩
  have hz : 0 < z k := by unfold z; positivity
  have h1 : 38 * z k ≤ u := by
    have e1 := mul_le_mul_of_nonneg_left hi hz.le
    have e2 := mul_le_mul_of_nonneg_right (hd i) hu.1
    linarith [hu.1]
  have h2 : 38 ≤ u * √(N k) := by
    rw [z, mul_one_div, div_le_iff₀ (sqrt_pos.mpr hN)] at h1
    exact h1
  have h3 := pow_le_pow_left₀ (by norm_num) h2 2
  rw [mul_pow, sq_sqrt hN.le] at h3
  have h4 : (ones k).card * u ^ 2 ≤ D (kr k) u ^ 2 := by
    rw [D_sq_eq]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (ones k))
      fun i _ _ => sq_nonneg (dpi (u * kr k i)))
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun j hj => ?_
    have he : kr k j = 1 := by simp [kr, (mem_filter.mp hj).2]
    rw [he, mul_one, dpi_eq (by rw [abs_of_nonneg hu.1]; exact hu.2), sq_abs]
  have h5 := mul_le_mul_of_nonneg_right hm (sq_nonneg u)
  nlinarith [zero_le_D (kr k) u]

lemma Contact.many (h : Contact a k r ρ) (ht : theta k ≤ 3.6) :
    N k / 8 ≤ (ones k).card := by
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

lemma Reference.scale (h : Reference a e U) (hr : |π * r - U| ≤ 50) :
    2950 ≤ r ∧ r ^ 2 * (∑ i, a i ^ 4) ≤ 3.35 := by
  have hh := abs_le.mp hr
  have hr0 : 2950 ≤ r := by apply le_of_mul_le_mul_left _ pi_pos; linarith [h.large, pi_lt_d4]
  have hx : π * r ≤ 1.006 * U := by linarith [h.large]
  have he := scale_fourth (mul_nonneg pi_pos.le (by linarith)) hx h.low
  rw [mul_pow, mul_assoc] at he
  refine ⟨hr0, le_of_mul_le_mul_left ?_ (by positivity : 0 < π ^ 2)⟩
  nlinarith [sq_nonneg π]

lemma Reference.coeffs (h : Reference a e U) (hc : Contact a k r ρ) :
    (∀ i, z k * kr k i ≤ 0.026) ∧ (∃ j, ∀ i, i ≠ j → z k * kr k i ≤ 0.0007) := by
  exact ⟨fun i => by linarith [hc.coord i (h.cap i), h.tiny i],
    e, fun i hi => by linarith [hc.coord i (h.cap i), h.ordinary i hi]⟩

lemma Reference.inner (h : Reference a e U) (hr : |π * r - U| ≤ 50)
    (hc : Contact a k r ρ) {p : Fin 2} (hp : (∑ i, k i) % 2 = ((p : ℕ) : ℤ)) :
    ∃ d, Inner k p d := by
  have hh := (h.scale hr).2
  have h4 : theta k ≤ 3.6 := by
    refine hc.theta_le hh (raw_le hc.large h.tiny hc) (by norm_num) ?_
    linarith [pow_le_pow_left₀ hc.nnρ hc.small 2]
  obtain ⟨hd, hj⟩ := h.coeffs hc
  obtain ⟨d, hb, i, hi⟩ := hc.maximum
  have hd' : d ≤ 0.026 := by rw [← hi]; exact hd i
  exact ⟨d, ⟨hc.nn, hp, hc.npos, hc.zle, hb, ⟨i, hi⟩, by linarith, by linarith,
    inner_gap hc.npos (hc.many h4) hd⟩, hd', h4, hj⟩

lemma Reference.single (h : Reference a e U) (hw : Local) (hr : |π * r - U| ≤ 50)
    (hn : ∀ i, 0 ≤ k i) (hp : (∑ i, k i) % 2 = 0)
    (he : √(dot (r • a - kr k) (r • a - kr k)) ≤ 0.82) : Target a := by
  obtain ⟨hr0, hb⟩ := h.scale hr
  have hc : Contact a k r 0.82 := ⟨h.unit, hn, hr0, le_rfl, he⟩
  obtain ⟨d, hi⟩ := h.inner hr hc (p := 0) hp
  exact hc.finish (by norm_num) h.free ((hc.mass_le hb).trans (by norm_num)) (hw.1 k d hi)

lemma Reference.odd (h : Reference a e U) (hw : Local) (hr : |π * r - U| ≤ 50)
    (hn : ∀ i, 0 ≤ k i) (hp : (∑ i, k i) % 2 = 1)
    (he : √(dot (r • a - kr k) (r • a - kr k)) ≤ 0.29) : Target a := by
  obtain ⟨hr0, hb⟩ := h.scale hr
  have hc : Contact a k r 0.29 := ⟨h.unit, hn, hr0, by norm_num, he⟩
  obtain ⟨d, hi⟩ := h.inner hr hc (p := 1) hp
  exact hc.finish (by norm_num) h.free ((hc.mass_le hb).trans (by norm_num)) (hw.2.1 k d hi)

lemma Reference.away (h : Reference a e U) (hw : Local) (hbad : ¬ Target a) : Away a U := by
  intro s hs
  refine le_gamma fun k hp => le_of_not_gt fun he => hbad ?_
  have h1 : D a |s - U| ≤ 0.82 * π + 13 := by
    have h2 := (err_ge a s k).trans he.le
    rcases abs_choice (s - U) with eq | eq
    · rw [eq]; linarith [D_sub_le a s U, h.hit]
    · rw [eq, D_neg_eq]; linarith [D_sub_le a s U, h.hit]
  have h2 : |s - U| ≤ 50 := by
    have h3 := h.ordinary_dist (abs_nonneg _) le_rfl (by linarith [pi_gt_three] :
      |s - U| + |s - U| ≤ 3000 * π)
    have h4 : D a |s - U| ≤ 17 := by linarith [pi_lt_four]
    nlinarith [pow_le_pow_left₀ (zero_le_D _ _) h4 2]
  have hr : |π * (s / π) - U| ≤ 50 := by rwa [mul_div_cancel₀ _ pi_pos.ne']
  have hpos := (h.scale hr).1
  rw [scale_err, mul_comm (0.82 : ℝ), mul_lt_mul_iff_right₀ pi_pos] at he
  obtain ⟨l, hn, hl, hd⟩ := abs_contact h.nn (by linarith) hp he.le
  exact h.single hw hr hn hl hd

lemma Reference.doubled (h : Reference a e U) (hw : Local) (hr : |π * r - U| ≤ 50)
    (hc : Contact a k (2 * r) 0.58) (hp : (∑ i, k i) % 2 = 0) (ho : 4 ≤ (odds k).card)
    (hlo : 3.999 ≤ theta k) (ht : 0.035 * N k ≤ (twos k).card) : Target a := by
  obtain ⟨hr0, hb⟩ := h.scale hr
  have hm : (2 * r) ^ 2 * (∑ i, a i ^ 4) ≤ 13.4 := by linarith
  have hz : z k ≤ 0.00017 := by
    rw [z, div_le_iff₀ (sqrt_pos.mpr hc.npos)]
    linarith [(abs_le.mp hc.root).1]
  have h4 := hc.theta_le hm (raw_le hc.large h.tiny hc) (by norm_num : (0 : ℝ) ≤ 14.4) (by norm_num)
  obtain ⟨hd, hj⟩ := h.coeffs hc
  obtain ⟨d, hbound, i, hi⟩ := hc.maximum
  have hh : Double k d := ⟨hc.nn, hp, hc.npos, hz, hbound, ⟨i, hi⟩,
    by rw [← hi]; exact hd i, hlo, h4, ht, ho, hj⟩
  exact hc.finish (by norm_num) h.free ((hc.mass_le hm).trans (by norm_num)) (hw.2.2.2 k d hh)

end
end Halfspace.Z
