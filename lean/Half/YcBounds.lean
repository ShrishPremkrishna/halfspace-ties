import Half.YcPhase
import Half.YaNorm

/-! # Numerical consequences of a failure of the strict slice bound -/

namespace Halfspace.Y
open Real Finset

variable {n q : ℕ} {a : Fin n → ℝ} {b : Fin q → ℝ}

theorem large_weight (hn : 12 ≤ n) (he : Even n) {w : ℝ}
    (hw : pn n ^ 2 * (n + w) ≤ 2 / π) : w ≤ 0.51 := by
  have h := hw.trans (pn_wallis he (by omega))
  rw [mul_comm _ (pn n ^ 2)] at h
  have h' := le_of_mul_le_mul_left h (pow_pos (pn_pos n) 2)
  have hn' : (12 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 1 / (8 * (n : ℝ) + 4) ≤ 0.01 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  linarith

private lemma large_scalar {t : ℝ} (ht : 12 ≤ t) :
    (t-1)/t * 0.51 - (t-2)/(2*(t-1)) < 0.013 := by
  have h : 0 < t-1 := by linarith
  have h' : 0 < t := by linarith
  field_simp
  nlinarith [sq_nonneg (t-12)]

theorem large_inverse (hn : 12 ≤ n) (he : Even n) (ha : ∑ i, a i = 0)
    (hv : dot a a + dot b b = 1)
    (hw : pn n ^ 2 * (n + weight (fun x y => Real.sign (form a b x y))) ≤ 2 / π) :
    E (fun x y => let z := |form a b x y| / scale n (dot a a)
                  z*(z-1)^2) < 0.013 := by
  have hn' : (12 : ℝ) ≤ n := by exact_mod_cast hn
  refine (inverse_moment (by omega) he ha hv).trans_lt (lt_of_le_of_lt ?_ (large_scalar hn'))
  exact sub_le_sub (mul_le_mul_of_nonneg_left (large_weight hn he hw)
    (div_nonneg (by linarith) (Nat.cast_nonneg n))) le_rfl

theorem large_phase (hn : 12 ≤ n) (he : Even n) (ha : ∑ i, a i = 0)
    (hv : dot a a + dot b b = 1)
    (hw : pn n ^ 2 * (n + weight (fun x y => Real.sign (form a b x y))) ≤ 2 / π) :
    1 - 0.2834 ≤ E (fun x y => cos (2*π / scale n (dot a a) * form a b x y)) := by
  refine le_trans ?_ (phase_mean (by omega) (large_inverse hn he ha hv hw).le)
  norm_num

/-- The size, four linear bounds, inverse moment cutoff and rounding radius. -/
inductive SmallCase : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → Prop
  | six : SmallCase 6 72041 650 1027 433 0.03249 0.2499
  | eight : SmallCase 8 71736 679 981 300 0.02170 0.181
  | ten : SmallCase 10 71544 708 954 245 0.01622 0.150

variable {M A H R : ℕ} {e L : ℝ}

lemma SmallCase.size (c : SmallCase n M A H R e L) : 6 ≤ n ∧ Even n := by
  cases c <;> norm_num

lemma SmallCase.scalar (c : SmallCase n M A H R e L) {w : ℝ}
    (hw : pn n ^ 2 * (n + w) ≤ 2 / π) :
    √w < M / 100000 ∧ ((n:ℝ)-1)/n * w - ((n:ℝ)-2)/(2*(n-1)) ≤ e := by
  have hpi : 2 / π ≤ (2 : ℝ)/3.1415926 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [pi_gt_d20])
  have h := hw.trans hpi
  cases c <;> norm_num [pn, Nat.choose] at h ⊢ <;>
    constructor
  all_goals
    try rw [sqrt_lt' (by norm_num)]
    linarith only [h]

lemma SmallCase.phase (c : SmallCase n M A H R e L) (ha : ∑ i, a i = 0)
    (hv : dot a a + dot b b = 1)
    (hw : pn n ^ 2 * (n + weight (fun x y => Real.sign (form a b x y))) ≤ 2 / π) :
    1 - 21.8*e ≤ E (fun x y => cos (2*π / scale n (dot a a) * form a b x y)) := by
  have hn : 4 ≤ n := le_trans (by decide) c.size.1
  exact phase_mean hn ((inverse_moment hn c.size.2 ha hv).trans (c.scalar hw).2)

end Halfspace.Y
