import Half.ZaWindow

/-! # Gaussian bounds at the center determined by the stable coordinates -/

namespace Halfspace.Z
open Finset Real MeasureTheory Filter X
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {e : Fin n} {s r t U : ℝ}

def lengths (a : Fin n → ℝ) (s : ℝ) : Set ℝ :=
  {x | ∃ k : Fin n → ℤ, (∑ i, k i) % 2 = 0 ∧ x = √(dot (err a s k) (err a s k))}

def gamma (a : Fin n → ℝ) (s : ℝ) := sInf (lengths a s)

lemma gamma_le {k : Fin n → ℤ} (hk : (∑ i, k i) % 2 = 0) :
    gamma a s ≤ √(dot (err a s k) (err a s k)) := by
  refine csInf_le ⟨0, ?_⟩ ⟨k, hk, rfl⟩
  rintro _ ⟨_, _, rfl⟩
  exact sqrt_nonneg _

lemma le_gamma {c : ℝ} (h : ∀ k : Fin n → ℤ, (∑ i, k i) % 2 = 0 →
    c ≤ √(dot (err a s k) (err a s k))) : c ≤ gamma a s := by
  refine le_csInf ⟨_, (fun _ => 0), by simp, rfl⟩ ?_
  rintro _ ⟨k, hk, rfl⟩
  exact h k hk

lemma gamma_ge (a : Fin n → ℝ) (s : ℝ) : D a s ≤ gamma a s :=
  le_gamma fun _ _ => err_ge _ _ _

lemma gamma_nn (a : Fin n → ℝ) (s : ℝ) : 0 ≤ gamma a s :=
  (zero_le_D _ _).trans (gamma_ge _ _)

lemma gamma_sub (a : Fin n → ℝ) (t s : ℝ) :
    gamma a (t - s) ≤ gamma a t + gamma a s := by
  rw [← sub_le_iff_le_add]
  apply le_gamma
  intro k hk
  rw [sub_le_comm]
  apply le_gamma
  intro l hl
  rw [sub_le_iff_le_add]
  have hp : (∑ i, (k - l) i) % 2 = 0 := by
    simp only [Pi.sub_apply, sum_sub_distrib]; omega
  have he : err a (t - s) (k - l) = (-1 : ℝ) • err a s l + err a t k := by
    ext i
    simp [err, kr]; ring
  refine (gamma_le hp).trans ?_
  rw [he]
  refine (sqrt_dot_add_le _ _).trans ?_
  rw [dot_smul_left, dot_smul_right, neg_one_mul, neg_one_mul, neg_neg]

def stable (a : Fin n → ℝ) (e : Fin n) (r : ℝ) : Fin n → ℝ :=
  fun i => if i ≠ e ∧ dpi (r * a i) ≤ 0.75 then a i else 0

lemma stable_dot (a : Fin n → ℝ) (e : Fin n) (r : ℝ) :
    dot a (stable a e r) = dot (stable a e r) (stable a e r) := by
  refine sum_congr rfl fun i _ => ?_
  unfold stable
  split <;> simp

lemma Normal.discard (h : Normal a e) (hr : 0 < residual a r) :
    dot (a - stable a e r) (a - stable a e r) ≤ a e ^ 2 + 0.00001 := by
  have hp (i : Fin n) :
      ((a - stable a e r) i) ^ 2 ≤ (if i = e then a e ^ 2 else 0) + 0.0000002 * dpi (r * a i) ^ 2 := by
    by_cases hi : i = e
    · subst i
      simp [stable]
      positivity
    rw [ite_eq_right hi, zero_add, Pi.sub_apply, stable]
    split
    · rw [sub_self]; norm_num; positivity
    · rename_i hn
      rw [sub_zero]
      have hd : 0.75 < dpi (r * a i) := lt_of_not_ge fun he => hn ⟨hi, he⟩
      nlinarith [pow_le_pow_left₀ (h.nn i) (h.ordinary i hi) 2]
  rw [dot_self_eq]
  refine (sum_le_sum (fun i _ => hp i)).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← D_sq_eq]
  simp only [sum_ite_eq', mem_univ, ite_true]
  linarith [pow_le_pow_left₀ (zero_le_D _ _) (residual_small hr) 2]

lemma Normal.stable_same (h : Normal a e) (ht : |t - r| ≤ 14) :
    dot (kr (nearest a t)) (stable a e r) = dot (kr (nearest a r)) (stable a e r) := by
  refine sum_congr rfl fun i _ => ?_
  unfold stable
  split
  · rename_i hi
    have hm := mul_le_mul ht (h.ordinary i hi.1) (h.nn i) (by norm_num)
    rw [← abs_of_nonneg (h.nn i), ← abs_mul] at hm
    have hd : |t * a i - π * nearest a r i| ≤ 0.76 := by
      rw [show t * a i - π * nearest a r i =
        (t - r) * a i + (r * a i - π * nearest a r i) by ring]
      refine (abs_add_le _ _).trans ?_
      change _ + dpi (r * a i) ≤ _
      linarith [hi.2]
    have he : nearest a t i = nearest a r i := by
      by_contra hn
      have hc : (1 : ℝ) ≤ |(nearest a t i : ℝ) - nearest a r i| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hn)
      have hx := abs_sub_le (t * a i - π * nearest a r i) 0 (t * a i - π * nearest a t i)
      rw [show t * a i - π * nearest a r i - (t * a i - π * nearest a t i) =
        π * ((nearest a t i : ℝ) - nearest a r i) by ring, abs_mul, abs_of_pos pi_pos,
        sub_zero, zero_sub, abs_neg] at hx
      change _ ≤ _ + dpi (t * a i) at hx
      linarith [mul_le_mul_of_nonneg_left hc pi_pos.le, dpi_le (t * a i), pi_gt_three]
    rw [kr, kr, he]
  · simp

structure Center (a : Fin n → ℝ) (e : Fin n) (r s : ℝ) : Prop where
  normal : Normal a e
  peak : 0 < residual a r
  orth : ∀ t, |t - r| ≤ 14 → dot (err a s (nearest a t)) (stable a e r) = 0

lemma Normal.kept (h : Normal a e) (hr : 0 < residual a r) :
    0.994 ≤ dot (stable a e r) (stable a e r) := by
  have he := h.discard hr
  rw [dot_sub_self, stable_dot, dot_self_eq a, h.unit] at he
  linarith [pow_le_pow_left₀ (h.nn e) (h.cap e) 2]

lemma Normal.center (h : Normal a e) (hr : 0 < residual a r) :
    ∃ s, Center a e r s := by
  have hu : 0 < dot (stable a e r) (stable a e r) := by linarith [h.kept hr]
  refine ⟨π * dot (kr (nearest a r)) (stable a e r) / dot (stable a e r) (stable a e r),
    h, hr, fun t ht => ?_⟩
  rw [err, dot_sub_left, dot_smul_left, dot_smul_left, stable_dot, h.stable_same ht,
    div_mul_cancel₀ _ hu.ne', sub_self]

lemma Center.crude (h : Center a e r s) (ht : |t - r| ≤ 14) :
    0.994 * (t - s) ^ 2 ≤ D a t ^ 2 := by
  set u := stable a e r
  have hu := h.normal.kept h.peak
  have hpos : 0 < dot u u := by linarith
  have he : err a t (nearest a t) = err a s (nearest a t) + (t - s) • a := by
    unfold err; rw [sub_smul]; abel
  have hp := dot_cs (err a t (nearest a t)) u
  rw [nearest_sq, he, dot_add_left, h.orth t ht, zero_add, dot_smul_left, stable_dot, mul_pow] at hp
  refine (mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans ((mul_le_mul_iff_left₀ hpos).mp ?_)
  linarith

lemma Center.near (h : Center a e r s) : |s - r| ≤ 7 := by
  have hh := h.crude (t := r) (by simp)
  rw [abs_sub_comm]
  nlinarith [sq_abs (r - s), pow_le_pow_left₀ (zero_le_D _ _) (residual_small h.peak) 2]

/-- The cross term sees just the discarded part of the normal. -/
lemma Center.sharp (h : Center a e r s) (ht : |t - r| ≤ 14) (hp : 0 < residual a t)
    {ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1) (hsmall : a e ^ 2 + 0.00001 ≤ ε ^ 2) :
    (1 - ε) * ((t - s) ^ 2 + gamma a s ^ 2) ≤ D a t ^ 2 := by
  set u := stable a e r
  set b := err a s (nearest a t)
  have hb := dot_self_nonneg b
  have hill : gamma a s ^ 2 ≤ dot b b :=
    (pow_le_pow_left₀ (gamma_nn _ _) (gamma_le (residual_even hp)) 2).trans_eq (sq_sqrt hb)
  have hd : √(dot (a - u) (a - u)) ≤ ε :=
    (sqrt_le_left he).mpr ((h.normal.discard h.peak).trans hsmall)
  have hdot : |dot b a| ≤ √(dot b b) * ε := by
    have hh := abs_dot_le b (a - u)
    rw [dot_sub_right, h.orth t ht, sub_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hd (sqrt_nonneg _))
  have hy : 2 * |(t - s) * dot b a| ≤ ε * ((t - s) ^ 2 + dot b b) := by
    rw [abs_mul]
    have h1 := mul_le_mul_of_nonneg_left hdot (abs_nonneg (t - s))
    have h2 := sq_nonneg (|t - s| - √(dot b b))
    rw [sub_sq, sq_abs, sq_sqrt hb] at h2
    linarith [mul_nonneg he h2]
  have heq : err a t (nearest a t) = b + (t - s) • a := by
    unfold b err; rw [sub_smul]; abel
  rw [← nearest_sq, heq, dot_add_self, dot_smul_right, dot_smul_left, dot_smul_right,
    dot_self_eq a, h.normal.unit]
  linarith [neg_le_abs ((t - s) * dot b a), mul_le_mul_of_nonneg_left hill (sub_nonneg.mpr he')]

end
end Halfspace.Z
