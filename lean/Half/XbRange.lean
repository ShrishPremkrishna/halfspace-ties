import Half.XbRound
import Half.XbSteps

/-! # Reducing the early resonance to the nearly flat case -/

namespace Halfspace.X
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {p : Fin 2} {d : ℝ} {w : Fin n → ℝ}

lemma kr_nonneg (hk : ∀ i, 0 ≤ k i) (i : Fin n) : 0 ≤ kr k i := by
  unfold kr; exact_mod_cast hk i

lemma d_nonneg (h : Profile k p d) : 0 ≤ d := by
  have hn : (univ : Finset (Fin n)).Nonempty := by
    by_contra! he
    have := h.pos
    unfold N at this
    rw [he, sum_empty] at this; linarith
  obtain ⟨i,-⟩ := hn
  exact (mul_nonneg (zpos h.pos).le (kr_nonneg h.nn i)).trans (h.bound i)

lemma z_sq (hn : 0 < N k) : z k ^ 2 = 1 / N k := by rw [z, div_pow, one_pow, sq_sqrt hn.le]

lemma theta_mul (hn : 0 < N k) : theta k * N k = ∑ i, kr k i ^ 4 :=
  div_mul_cancel₀ _ hn.ne'

lemma int_gap (hk : ∀ i, 0 ≤ k i) (i : Fin n) :
    3 * (kr k i ^ 2 - (if k i = 1 then 1 else 0)) ≤ kr k i ^ 4 - kr k i ^ 2 ∧
    0 ≤ kr k i ^ 4 - kr k i ^ 2 := by
  have hi := hk i
  rcases (show k i = 0 ∨ k i = 1 ∨ 2 ≤ k i by omega) with h | h | h
  · simp [kr, h]
  · norm_num [kr, h]
  · have hh : (2:ℝ) ≤ kr k i := by unfold kr; exact_mod_cast h
    have hh' : 4 ≤ kr k i ^ 2 := by nlinarith
    rw [ite_eq_right (by omega)]
    constructor <;> nlinarith [mul_nonneg (sq_nonneg (kr k i)) (sub_nonneg.mpr hh')]

lemma theta_ge (h : Profile k p d) : 1 ≤ theta k := by
  rw [theta, le_div_iff₀ h.pos, one_mul]
  exact sum_le_sum fun i _ => sub_nonneg.mp (int_gap h.nn i).2

lemma many_ones (h : Profile k p d) (ht : theta k ≤ 1.04) : 0.98 * N k ≤ (ones k).card := by
  have he := sum_le_sum (s := univ) fun i _ => (int_gap h.nn i).1
  rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, ← theta_mul h.pos] at he
  have h1 : ∑ i, (if k i = 1 then (1:ℝ) else 0) = (ones k).card := by simp [ones]
  rw [h1] at he
  change 3 * (N k - (ones k).card) ≤ theta k * N k - N k at he
  linarith [mul_le_mul_of_nonneg_right ht h.pos.le, h.pos]

lemma max_fourth (h : Early k p d w) :
    d^4 ≤ (theta k - 1 + d^2) * z k ^ 2 := by
  obtain ⟨i, hi⟩ := h.attained
  have h1 := single_le_sum (s := univ) (f := fun j => kr k j ^ 4 - kr k j ^ 2)
    (fun j _ => (int_gap h.nn j).2) (mem_univ i)
  rw [sum_sub_distrib, ← theta_mul h.pos] at h1
  change kr k i ^ 4 - kr k i ^ 2 ≤ theta k * N k - N k at h1
  have he : z k ^ 2 * N k = 1 := by rw [z_sq h.pos, div_mul_cancel₀ _ h.pos.ne']
  rw [← hi]
  calc
    _ ≤ ((theta k * N k - N k) + kr k i ^ 2) * z k ^ 4 := by
      rw [mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by linear_combination (theta k - 1) * z k ^ 2 * he

lemma max_small (h : Early k p d w) {b m : ℝ} (hb : theta k ≤ b)
    (hm : 0 ≤ m) (hn : (b - 1 + 0.00014^2) * (1.01 / 10^9)^2 ≤ m^4) : d ≤ m := by
  have hd := d_nonneg h.toProfile
  have ht := theta_ge h.toProfile
  have hz := zpos h.pos
  have hu := h.d_le
  have hl := h.tiny
  have hi : d ^ 4 ≤ m ^ 4 := by
    refine (max_fourth h).trans (le_trans ?_ hn)
    have : 0 ≤ theta k - 1 + d ^ 2 := by nlinarith
    gcongr; linarith
  exact le_of_pow_le_pow_left₀ (by norm_num : (4:ℕ) ≠ 0) hm hi

lemma loss_bound (h : Early k p d w) (hx : Excess k p d w)
    (hl : N k * (W (kr k + w) / k0 ^ 2 - 1) < 0.00001)
    {b m e t : ℝ} (ht : theta k ≤ b) (hm : 0 ≤ m) (ht' : 0 ≤ t) (hb : b ≤ t^2)
    (hn : (b - 1 + 0.00014^2) * (1.01 / 10^9)^2 ≤ m^4) (he : eps k ≤ e) :
    (theta k - 1)/6 + Delta p w < 0.00001 + 8.4 * (1.26*m + e + 2*m*t + 1/10^7) + 2/10^7 := by
  have hd := max_small h ht hm hn
  have hd' := d_nonneg h.toProfile
  have ht'' := sqrt_le_iff.mpr ⟨ht', ht.trans hb⟩
  have hs := h.size
  have hep : 0 ≤ eps k := by unfold eps; split <;> norm_num
  have hi : 2 * (√(dot w w) + 1) * (1.26*d + eps k + 2*d*√(theta k) + 1/10^7) ≤
      8.4 * (1.26*m + e + 2*m*t + 1/10^7) := by
    have h' : 2 * (√(dot w w) + 1) ≤ 8.4 := by linarith
    gcongr
  unfold Excess at hx
  linarith

lemma near_flat (h : Early k p d w) (hx : Excess k p d w)
    (hl : N k * (W (kr k + w) / k0 ^ 2 - 1) < 0.00001) :
    theta k ≤ 1.0025 ∧ d ≤ 0.0000081 ∧ Delta p w < 0.00037 := by
  have hn := delta_nn p h.rounded h.nonzero
  have ht := theta_ge h.toProfile
  have h1 : theta k ≤ 1.04 := by
    have := loss_bound h hx hl (m := 0.000044) (t := 1.88) (e := 6/10^5) h.flat
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by unfold eps; split <;> norm_num)
    linarith
  have he : eps k ≤ 11/10^6 := by simp [eps, h1]
  have h2 : theta k ≤ 1.01 := by
    have := loss_bound h hx hl (m := 0.0000154) (t := 1.02) h1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) he
    linarith
  have h3 : theta k ≤ 1.0025 := by
    have := loss_bound h hx hl (m := 0.0000109) (t := 1.02) h2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) he
    linarith
  have := loss_bound h hx hl (m := 0.0000081) (t := 1.02) h3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) he
  exact ⟨h3, max_small h h3 (by norm_num) (by norm_num), by linarith⟩

end
end Halfspace.X
