import Half.XaProject

/-! # Changing parity by moving one signed unit into the integer vector -/

namespace Halfspace.X
open Real Finset
variable {n : ℕ} {k l : Fin n → ℤ} {p : Fin 2} {d : ℝ} {w V : Fin n → ℝ}

lemma early_narrow (h : Early k p d w) (ht : theta k ≤ 1.0025) (hd : d ≤ 0.0000081) :
    Narrow k p d := by
  have ht' : theta k ≤ 1.04 := by linarith
  obtain ⟨j, hj⟩ := h.ordinary
  exact ⟨h.toProfile, by linarith [h.tiny], ht', many_ones h.toProfile ht', by linarith,
    j, fun i hi => (hj i hi).trans (by norm_num)⟩

lemma size_change (h : Narrow k p d) (hv : dot V V = 1) (he : kr l = kr k + V) :
    N k ≤ 1.01 * N l ∧ N l ≤ 2 * N k ∧ 0 < N l ∧ z l ≤ 1.005 * z k := by
  have hn := narrow_large h
  have h1 : N l = N k + 2 * dot (kr k) V + 1 := by
    change (∑ i, kr l i ^ 2) = _
    rw [← dot_self_eq, he, dot_add_self, hv, dot_self_eq]
    rfl
  have h2 : dot (kr k) V ^ 2 ≤ N k := by
    have := dot_cs (kr k) V
    rw [hv, mul_one, dot_self_eq] at this
    exact this
  have h3 : N k ≤ 1.01 * N l := by nlinarith [sq_nonneg (dot (kr k) V + 200)]
  have h4 : N l ≤ 2 * N k := by nlinarith [sq_nonneg (dot (kr k) V - 2)]
  have h5 : 0 < N l := by linarith
  refine ⟨h3, h4, h5, le_of_sq_le_sq ?_ (by have := zpos h.pos; positivity)⟩
  rw [mul_pow, z_sq h5, z_sq h.pos, mul_one_div, div_le_div_iff₀ h5 h.pos]
  linarith

lemma fourth_change (h : Narrow k p d) (ht : theta k ≤ 1.0025) (hv : dot V V = 1)
    (he : kr l = kr k + V) : theta l ≤ 1.04 := by
  obtain ⟨h1, -, h3, -⟩ := size_change h hv he
  have hpt (i) : kr l i ^ 4 ≤ 1.0201 * kr k i ^ 4 + 8100000000 * V i ^ 2 := by
    have hvi : |V i / 2| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      gcongr
      exact le_of_sq_le_sq (by rw [sq_abs, one_pow, ← hv]; exact sq_le_dot V i) zero_le_one
    have e := quartic_shift (kr k i + V i / 2) _ hvi
    rw [show kr k i + V i / 2 + V i / 2 = kr l i by rw [he, Pi.add_apply]; ring] at e
    linarith [quartic_shift (kr k i) _ hvi, sq_nonneg (V i)]
  have hh := sum_le_sum fun i (_ : i ∈ univ) => hpt i
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← dot_self_eq, hv, ← theta_mul h.pos] at hh
  rw [theta, div_le_iff₀ h3]
  linarith [mul_le_mul_of_nonneg_right ht h.pos.le, narrow_large h]

lemma shifted_many (hn : 0 < N l) (h : ∀ i, 0 ≤ l i) (ht : theta l ≤ 1.04) :
    0.98 * N l ≤ (ones l).card := by
  have he := sum_le_sum (s := univ) fun i _ => (int_gap h i).1
  rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, ← theta_mul hn] at he
  have h1 : ∑ i, (if l i = 1 then (1:ℝ) else 0) = (ones l).card := by simp [ones]
  rw [h1] at he
  change 3 * (N l - (ones l).card) ≤ theta l * N l - N l at he
  linarith [mul_le_mul_of_nonneg_right ht hn.le, hn]

lemma shifted_narrow (h : Early k p d w) (ht : theta k ≤ 1.0025) (hd : d ≤ 0.0000081)
    (hv : dot V V = 1) (he : kr l = kr k + V) (hn : ∀ i, 0 ≤ l i) (hp : (∑ i, l i) % 2 = 0) :
    Narrow l 0 0.0000083 ∧ N l ≤ 2 * N k := by
  have hk := early_narrow h ht hd
  obtain ⟨-, h2, h3, h4⟩ := size_change hk hv he
  have h5 := fourth_change hk ht hv he
  have h6 := shifted_many h3 hn h5
  have htiny : z l ≤ 1.02 / 10 ^ 9 := by linarith [h.tiny]
  have hi (i) : z l * kr l i ≤ 1.005 * (z k * kr k i) + z l := by
    have hvi : V i ≤ 1 := by nlinarith [sq_le_dot V i]
    rw [he, Pi.add_apply, mul_add]
    linarith [mul_le_mul_of_nonneg_right h4 (kr_nonneg h.nn i), mul_le_mul_of_nonneg_left hvi (zpos h3).le]
  have hb (i) : z l * kr l i ≤ 0.0000083 := by linarith [hi i, h.bound i]
  have hg := gap_ones h3 (by linarith) (fun i => by linarith [hb i])
  obtain ⟨j, hj⟩ := h.ordinary
  exact ⟨⟨⟨hn, by simpa using hp, h3, by linarith, hb, by norm_num, by linarith, hg⟩,
    htiny, h5, h6, le_rfl, j, fun i hij => by
      change z l * kr l i ≤ _
      linarith [hi i, hj i hij]⟩, h2⟩

end Halfspace.X
