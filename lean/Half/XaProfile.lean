import Half.XaRound
import Half.XaExcess

/-! # Passing from a resonance to a finite lattice profile -/

namespace Halfspace.X
open Real Finset

variable {n : ℕ} {a w : Fin n → ℝ} {k : Fin n → ℤ} {r A t : ℝ}

def Gap (k : Fin n → ℤ) : Prop :=
  ∀ u ∈ Set.Icc (0 : ℝ) (π / 2), (∃ i, 1 ≤ u * kr k i) → 9.5 ≤ D (kr k) u

lemma gap_ones (hN : 0 < N k) (hm : N k / 6 ≤ (ones k).card)
    (hd : ∀ i, z k * kr k i ≤ 0.00014) : Gap k := by
  rintro u hu ⟨i, hi⟩
  have hz : 0 < z k := by unfold z; positivity
  have h1 : 100 * z k ≤ u := by
    have e1 := mul_le_mul_of_nonneg_left hi hz.le
    have e2 := mul_le_mul_of_nonneg_right (hd i) hu.1
    linarith [hu.1]
  have h2 : 100 ≤ u * √(N k) := by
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

lemma Rounded.late_gap (h : Rounded a k w r) {U : ℝ} (hw : Window a A U)
    (ht : t ≤ 1.4 * U) (hr : |π * r - t| ≤ 3) (hs : π * √(dot w w) ≤ 1) : Gap k := by
  rintro u hu ⟨i, hi⟩
  have hr0 : 0 < r := by linarith [h.large]
  have h1 : kr k i ≤ r * 0.0002 := by
    have h2 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((hw.bound i).trans hw.small)) hr0.le
    linarith [h.entry i, (abs_le.mp (h.half i)).1, h.large]
  have h2 : 5000 ≤ u * r := by linarith [mul_le_mul_of_nonneg_left h1 hu.1]
  have h3 : u * r < U := by
    linarith [mul_le_mul_of_nonneg_right hu.2 hr0.le, (abs_le.mp hr).2, hw.start, hw.large]
  have h4 : 10 ≤ D a (u * r) := by
    rcases le_total (1 / A) (u * r) with hl | hl
    · exact (hw.sep _ hl h3).le
    have he := D_small a hw.unit (t := u * r) fun j => by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ u * r)]
      calc _ ≤ 1 / A * A := mul_le_mul hl (hw.bound j) (abs_nonneg _) (by have := hw.pos; positivity)
        _ ≤ _ := by rw [div_mul_cancel₀ _ hw.pos.ne']; linarith [pi_gt_three]
    rw [he]
    linarith [le_abs_self (u * r)]
  have h5 := D_add_vec (kr k) w u
  rw [h.eqn, D_smul, abs_of_nonneg hu.1] at h5
  linarith [mul_le_mul_of_nonneg_right hu.2 (sqrt_nonneg (dot w w))]

lemma Rounded.profile (h : Rounded a k w r) (hd : ∀ i, |a i| ≤ 0.00013)
    (hz : z k ≤ 2 / 10 ^ 8) (ht : theta k ≤ 10) (hg : Gap k) :
    ∃ p d, Profile k p d ∧ ∃ i, z k * kr k i = d := by
  have hne : (univ : Finset (Fin n)).Nonempty := by
    by_contra! h0
    have hh := h.unit
    simp [h0] at hh
  obtain ⟨j, -, hj⟩ := exists_max_image univ (fun i => z k * kr k i) hne
  let p : Fin 2 := ⟨(∑ i, k i).toNat % 2, Nat.mod_lt _ (by decide)⟩
  have hpar : (∑ i, k i) % 2 = ((p : ℕ) : ℤ) := by
    have h0 : 0 ≤ ∑ i, k i := sum_nonneg fun i _ => h.nn i
    simp [p, Int.toNat_of_nonneg h0]
  exact ⟨p, _, ⟨h.nn, hpar, h.npos, hz, fun i => hj i (mem_univ _),
    by linarith [h.coeff j, hd j], ht, hg⟩, j, rfl⟩

lemma Rounded.free (h : Rounded a k w r) (hf : ∀ x, lin a x ≠ 0) :
    ∀ x, lin (kr k + w) x ≠ 0 := by
  intro x
  rw [h.eqn, lin_smul]
  exact mul_ne_zero (by linarith [h.large]) (hf x)

lemma Rounded.finish (h : Rounded a k w r) (hb : (∑ i, a i ^ 4) * N k ≤ 10)
    (hg : 0.00001 ≤ N k * (W (kr k + w) / k0 ^ 2 - 1)) :
    2 / π + 1 / 10 ^ 7 * ∑ i, a i ^ 4 ≤ W a := by
  rw [h.eqn, W_smul _ (show 0 < r by linarith [h.large])] at hg
  have hk := k0_pos
  have h1 := mul_le_mul_of_nonneg_right hg (sq_nonneg k0)
  rw [mul_assoc, sub_mul, div_mul_cancel₀ _ (by positivity), one_mul] at h1
  rw [← k0_sq]
  apply le_of_mul_le_mul_left _ h.npos
  linarith [pow_le_pow_left₀ (by norm_num) k0_lower 2]

lemma early_hit
    (he : EarlyClaim n)
    (hc : ∀ (k : Fin n → ℤ) p d, Profile k p d → Estimates k p d)
    (hz : ∀ (k : Fin n → ℤ) d, Profile k 0 d → Central k)
    (ha : ∑ i, a i ^ 2 = 1) (ha0 : ∀ i, 0 ≤ a i)
    (hd : ∀ i, |a i| ≤ A) (hA : 0 < A) (hs : A ≤ 0.00013)
    (hb : √(∑ i, a i ^ 4) ≤ 1.61 / 10 ^ 8)
    (hj : ∃ j, ∀ i, i ≠ j → |a i| ≤ 1 / 10 ^ 9) (hf : ∀ x, lin a x ≠ 0)
    (ht : 1 / A ≤ t) (hD : D a t ≤ 10) (ht' : √(∑ i, a i ^ 4) * t ≤ 5.8) :
    2 / π + 1 / 10 ^ 7 * ∑ i, a i ^ 4 ≤ W a := by
  obtain ⟨k, w, r, h, hr, -⟩ := rounding ha ha0 hd hA hs ht le_rfl hD hb
  set b := √(∑ i, a i ^ 4)
  have hb0 : 0 ≤ b := sqrt_nonneg _
  have hr0 : 0 ≤ r := by linarith [h.large]
  have h1 : b * r ≤ 1.848 := by
    have h2 := mul_le_mul_of_nonneg_left (abs_le.mp hr).2 hb0
    have h3 := mul_le_mul_of_nonneg_right pi_gt_d2.le (mul_nonneg hb0 hr0)
    linarith
  have h2 := h.mass_bound hb h1
  have h3 := (h.fourth (by linarith [(sqrt_le_left (by norm_num)).mp hb])).1
  have h4 : theta k ≤ 3.5 := by linarith
  have hm := h.many h4
  obtain ⟨j, hj⟩ := hj
  have htiny := h.tiny hm hj
  have hgap := gap_ones h.npos hm (fun i => by linarith [h.coeff i, hd i])
  obtain ⟨p, d, hp, hat⟩ := h.profile (fun i => (hd i).trans hs) (by linarith) (by linarith) hgap
  have hfree := h.free hf
  have hearly : Early k p d w := ⟨hp, hat, h4, hm, htiny,
    ⟨j, fun i hij => by linarith [h.coeff i, hj i hij]⟩, h.orth, h.size, h.half, h.nonneg, hfree,
    fun h0 => central_nonzero (hz k d (h0 ▸ hp)) hfree⟩
  exact h.finish (by linarith) (he hc k p d w hearly (early_excess hearly (hc k p d hp)))

lemma late_hit
    (hc : ∀ (k : Fin n → ℤ) p d, Profile k p d → Estimates k p d)
    (hz : ∀ (k : Fin n → ℤ) d, Profile k 0 d → Central k)
    (ha0 : ∀ i, 0 ≤ a i) (hb : √(∑ i, a i ^ 4) ≤ 1.61 / 10 ^ 8)
    (hf : ∀ x, lin a x ≠ 0) {U : ℝ} (hu : Window a A U)
    (hu1 : 5.8 ≤ √(∑ i, a i ^ 4) * U) (hu2 : √(∑ i, a i ^ 4) * U ≤ 7)
    (ht : t ∈ Set.Icc U (1.4 * U)) (hD : D a t ≤ 1) :
    2 / π + 1 / 10 ^ 7 * ∑ i, a i ^ 4 ≤ W a := by
  obtain ⟨k, w, r, h, hr, hs⟩ := rounding hu.unit ha0 hu.bound hu.pos hu.small
    (hu.start.trans ht.1) (by norm_num) hD hb
  have hr3 : |π * r - t| ≤ 3 := by linarith
  set b := √(∑ i, a i ^ 4)
  have hb0 : 0 ≤ b := sqrt_nonneg _
  have hr0 : 0 ≤ r := by linarith [h.large]
  have h1 : 1.845 ≤ b * r ∧ b * r ≤ 3.122 := by
    have h2 := mul_le_mul_of_nonneg_left (abs_le.mp hr).2 hb0
    have h3 := mul_le_mul_of_nonneg_right pi_gt_d2.le (mul_nonneg hb0 hr0)
    have h4 := mul_le_mul_of_nonneg_left (abs_le.mp hr).1 hb0
    have h5 := mul_le_mul_of_nonneg_right pi_lt_d4.le (mul_nonneg hb0 hr0)
    have h6 := mul_le_mul_of_nonneg_left ht.1 hb0
    have h7 := mul_le_mul_of_nonneg_left ht.2 hb0
    constructor <;> linarith
  have h2 := h.mass_bound hb h1.2
  have h3 := h.fourth (by linarith [(sqrt_le_left (by norm_num)).mp hb])
  have h4 : 3.36 ≤ theta k := by
    have h5 := pow_le_pow_left₀ (by norm_num) h1.1 2
    unfold b at h5
    rw [mul_pow, sq_sqrt (by positivity)] at h5
    have h6 := mul_le_mul_of_nonneg_left (show r ^ 2 ≤ N k by rw [h.norm]; linarith [dot_self_nonneg w])
      (show 0 ≤ ∑ i, a i ^ 4 by positivity)
    linarith [h3.2]
  have hsmall : z k ≤ 2 / 10 ^ 8 := by
    have h5 : 10 ^ 8 ≤ r := by nlinarith [h1.1]
    have h6 : 0 ≤ z k := by unfold z; positivity
    nlinarith [h.z_bound]
  have hgap := h.late_gap hu ht.2 hr3 hs
  obtain ⟨p, d, hp, -⟩ := h.profile (fun i => (hu.bound i).trans hu.small)
    hsmall (by linarith [h3.1]) hgap
  have hsize : √(dot w w) ≤ 0.32 := by nlinarith [pi_gt_d2, sqrt_nonneg (dot w w)]
  refine h.finish (by linarith) ?_
  exact le_trans (by norm_num) (late_gain hp (hc k p d hp) (fun h0 => hz k d (h0 ▸ hp))
    h.orth (h.free hf) hsize h4)

end Halfspace.X
