import Half.ZaContact
import Half.ZaBins

/-! # Counts at a doubled contact -/

namespace Halfspace.Z
open Real Finset X
variable {n : ℕ} {a : Fin n → ℝ} {e : Fin n} {U r : ℝ} {k : Fin n → ℤ}

lemma reference_shift (hr : |π * r - U| ≤ 50) : |r - U / π| ≤ 16 := by
  apply le_of_mul_le_mul_left _ pi_pos
  rw [← abs_of_pos pi_pos, ← abs_mul, abs_of_pos pi_pos, mul_sub, mul_div_cancel₀ _ pi_pos.ne']
  linarith only [hr,pi_gt_d2]

lemma Reference.distance (h : Reference a e U) (hr : |π * r - U| ≤ 50)
    (hc : Contact a k (2 * r) 0.58) :
    ∑ i, (2 * kr (nearest a U) i - kr k i)^2 ≤ 1764 := by
  let R := U / π
  let j := nearest a U
  let b := R • a - kr j
  let c := (r - R) • a
  let w := (2*r) • a - kr k
  have hb : √(dot b b) ≤ 4.2 := by
    have he := scale_err a j U
    rw [nearest_sq, sqrt_sq (zero_le_D _ _)] at he
    apply le_of_mul_le_mul_left _ pi_pos
    change D a U = π * √(dot b b) at he
    linarith only [he,h.hit,pi_gt_d2]
  have hc' : √(dot c c) ≤ 16 := by
    unfold c
    rw [dot_smul_left,dot_smul_right,dot_self_eq,h.unit,mul_one,sqrt_mul_self_eq_abs]
    exact reference_shift hr
  have hw : √(dot w w) ≤ 0.58 := hc.size
  have hbc := sqrt_dot_add_le b c
  have ht := sqrt_dot_add_le ((-2 : ℝ) • (b+c)) w
  have he : (-2 : ℝ) • (b+c) + w = (2 : ℝ) • kr j - kr k := by
    unfold b c w; module
  rw [he,dot_smul_left,dot_smul_right,← mul_assoc,sqrt_mul (mul_self_nonneg _),
    sqrt_mul_self_eq_abs,abs_of_neg (by norm_num : (-2:ℝ) < 0)] at ht
  have hh : √(dot ((2 : ℝ) • kr j - kr k) ((2 : ℝ) • kr j - kr k)) ≤ 42 := by
    linarith only [hb,hc',hw,hbc,ht]
  have hs := (sqrt_le_left (by norm_num : (0:ℝ) ≤ 42)).mp hh
  rw [dot_self_eq] at hs
  exact hs.trans (by norm_num)

lemma doubled_counts (j k : Fin n → ℤ)
    (hd : ∑ i, (2 * kr j i - kr k i)^2 ≤ 1764) :
    ((ones k).card : ℝ) ≤ 1764 ∧ ((ones j).card : ℝ) ≤ (twos k).card + (1764:ℝ) := by
  have h1 (i) (hne : 2*j i ≠ k i) : 1 ≤ (2 * kr j i - kr k i)^2 := by
    have ha : 1 ≤ |2*j i - k i| := by
      have := abs_pos.mpr (sub_ne_zero.mpr hne)
      omega
    have ha' : (1:ℝ) ≤ |2 * kr j i - kr k i| := by unfold kr; exact_mod_cast ha
    have ht := pow_le_pow_left₀ (by norm_num) ha' 2
    rwa [sq_abs,one_pow] at ht
  have h2 (i) : (if k i = 1 then (1:ℝ) else 0) ≤ (2 * kr j i - kr k i)^2 := by
    split_ifs
    · exact h1 i (by omega)
    · exact sq_nonneg _
  have h3 (i) : (if j i = 1 then (1:ℝ) else 0) ≤
      (if k i = 2 then 1 else 0) + (2 * kr j i - kr k i)^2 := by
    split_ifs
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · rw [zero_add]; exact h1 i (by omega)
    · positivity
    · positivity
  constructor
  · have he := (sum_le_sum (s := univ) fun i _ => h2 i).trans hd
    simpa [ones] using he
  · have he := sum_le_sum (s := univ) fun i _ => h3 i
    rw [sum_add_distrib] at he
    simpa [ones,twos] using he.trans (add_le_add le_rfl hd)

lemma Reference.counts (h : Reference a e U) (hr : |π * r - U| ≤ 50)
    (hc : Contact a k (2 * r) 0.58) :
    3.999 ≤ theta k ∧ 0.035 * N k ≤ (twos k).card := by
  obtain ⟨h1,h2⟩ := doubled_counts _ _ (h.distance hr hc)
  constructor
  · have he := sum_le_sum (s := univ) fun i _ => (int_gap hc.nn i).1
    rw [← mul_sum,sum_sub_distrib,sum_sub_distrib] at he
    have hi : ∑ i, (if k i = 1 then (1:ℝ) else 0) = (ones k).card := by simp [ones]
    rw [hi] at he
    change 3 * (N k - (ones k).card) ≤ (∑ i, kr k i ^ 4) - N k at he
    rw [theta,le_div_iff₀ hc.npos]
    linarith only [he,h1,hc.norm.1,pow_le_pow_left₀ (by norm_num) hc.large 2]
  · have hR : 2990 ≤ U / π := by rw [le_div_iff₀ pi_pos]; linarith [h.large,pi_lt_d4]
    have hu : 2 * r ≤ 2.02 * (U / π) := by linarith only [hR,(abs_le.mp (reference_shift hr)).2]
    linarith only [hc.norm.2,pow_le_pow_left₀ hc.pos.le hu 2,h.many,h2,
      pow_le_pow_left₀ (by norm_num) hR 2]

end Halfspace.Z
