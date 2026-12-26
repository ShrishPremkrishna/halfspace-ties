import Half.Cube
import Half.Basic

/-! # Algebra for the cases near a tie -/

namespace Halfspace

open Real Finset

variable {n : ℕ}

/-! ### The normalized vector -/

/-- `b / |b|` -/
noncomputable def hat (b : Fin n → ℝ) : Fin n → ℝ := (√(dot b b))⁻¹ • b

lemma hat_dot (b a : Fin n → ℝ) : dot (hat b) a = (√(dot b b))⁻¹ * dot b a := dot_smul_left _ _ _

lemma hat_self {b : Fin n → ℝ} (hb : b ≠ 0) : dot (hat b) (hat b) = 1 := by
  have h : 0 < dot b b := lt_of_le_of_ne (dot_self_nonneg b) fun h => hb ((dot_self_eq_zero b).1 h.symm)
  have hs := sqrt_pos.2 h
  rw [hat, dot_smul_left, dot_smul_right]
  nth_rw 3 [← mul_self_sqrt h.le]
  field_simp

lemma hat_self_le (b : Fin n → ℝ) : dot (hat b) (hat b) ≤ 1 := by
  rcases eq_or_ne b 0 with rfl | h
  · simp [hat]
  · exact (hat_self h).le

lemma lin_hat (b : Fin n → ℝ) (x : Cube n) : lin b x = √(dot b b) * lin (hat b) x := by
  rcases eq_or_ne b 0 with rfl | h
  · simp [hat]
  · have : 0 < dot b b := lt_of_le_of_ne (dot_self_nonneg b) fun h' => h ((dot_self_eq_zero b).1 h'.symm)
    have hs := sqrt_pos.2 this
    rw [hat, lin_smul]; field_simp

lemma hat_pos {b : Fin n → ℝ} (hb : b ≠ 0) : 0 < √(dot b b) :=
  sqrt_pos.2 (lt_of_le_of_ne (dot_self_nonneg b) fun h => hb ((dot_self_eq_zero b).1 h.symm))

/-- `tie_ineq`, divided by the length of `b`. -/
lemma tie_hat (l : Fin n → ℝ) {b : Fin n → ℝ} (hb : b ≠ 0) (x : Cube n) (h : lin (l + b) x ≠ 0) :
    Real.sign (lin l x) * lin (hat b) x + |lin (hat b) x| * (if lin l x = 0 then 1 else 0) ≤ Real.sign (lin (l + b) x) * lin (hat b) x := by
  have hβ := hat_pos hb
  have hB := lin_hat b x
  rw [lin_add] at h ⊢
  have h2 := tie_ineq _ _ h
  generalize Real.sign (lin l x + lin b x) = S at h2 ⊢
  rw [hB, abs_mul, abs_of_pos hβ] at h2
  refine le_of_mul_le_mul_left ?_ hβ
  refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq (by ring)))
  split_ifs <;> ring

/-- The weight in the direction `b`. -/
lemma hat_weight {b : Fin n → ℝ} (hb : b ≠ 0) (f : Cube n → ℝ) : (Ex fun x => f x * lin b x) ^ 2 / dot b b = (Ex fun x => f x * lin (hat b) x) ^ 2 := by
  have hbb : 0 < dot b b := sqrt_pos.1 (hat_pos hb)
  have : ∀ x, f x * lin b x = √(dot b b) * (f x * lin (hat b) x) := fun x => by
    have := lin_hat b x; rw [this]; ring
  rw [Ex_congr this, Ex_mul_left, mul_pow, sq_sqrt hbb.le]; field_simp

/-! ### Projection to the complement of a line -/

/-- `λ l - k`, orthogonal to `l`. -/
lemma proj_facts (k l : Fin n → ℝ) : dot ((dot k l / dot l l) • l - k) l = 0 ∧
    dot ((dot k l / dot l l) • l - k) ((dot k l / dot l l) • l - k) ≤ dot (l - k) (l - k) ∧
    (dot l l ≠ 0 → dot ((dot k l / dot l l) • l - k) ((dot k l / dot l l) • l - k) = dot (l - k) (l - k) - dot (l - k) l ^ 2 / dot l l) := by
  rcases eq_or_ne l 0 with rfl | hl
  · simp
  have h : 0 < dot l l := lt_of_le_of_ne (dot_self_nonneg l) fun h => hl ((dot_self_eq_zero l).1 h.symm)
  have e1 : dot ((dot k l / dot l l) • l - k) l = 0 := by rw [dot_sub_left, dot_smul_left]; field_simp; ring
  have e2 : dot ((dot k l / dot l l) • l - k) ((dot k l / dot l l) • l - k) = dot (l - k) (l - k) - dot (l - k) l ^ 2 / dot l l := by
    simp only [dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right, dot_comm l k]
    field_simp; ring
  refine ⟨e1, ?_, fun _ => e2⟩
  rw [e2]
  have : 0 ≤ dot (l - k) l ^ 2 / dot l l := by positivity
  linarith

/-! ### Bessel's inequality with two and three vectors -/

lemma W_ge2 (a e1 e2 : Fin n → ℝ) (h : dot e1 e2 = 0) :
    (Ex fun x => Real.sign (lin a x) * lin e1 x) ^ 2 / dot e1 e1 + (Ex fun x => Real.sign (lin a x) * lin e2 x) ^ 2 / dot e2 e2 ≤ W a := by
  have := W_ge a ![e1, e2] (by
    intro p q hpq
    fin_cases p <;> fin_cases q <;> simp_all [dot_comm])
  simpa [Fin.sum_univ_two] using this

lemma W_ge3 (a e1 e2 e3 : Fin n → ℝ) (h12 : dot e1 e2 = 0) (h13 : dot e1 e3 = 0) (h23 : dot e2 e3 = 0) :
    (Ex fun x => Real.sign (lin a x) * lin e1 x) ^ 2 / dot e1 e1 + (Ex fun x => Real.sign (lin a x) * lin e2 x) ^ 2 / dot e2 e2
      + (Ex fun x => Real.sign (lin a x) * lin e3 x) ^ 2 / dot e3 e3 ≤ W a := by
  have := W_ge a ![e1, e2, e3] (by
    intro p q hpq
    have h21 := (dot_comm e2 e1).trans h12
    have h31 := (dot_comm e3 e1).trans h13
    have h32 := (dot_comm e3 e2).trans h23
    fin_cases p <;> fin_cases q <;> simp_all)
  simpa [Fin.sum_univ_three] using this

/-! ### Squares -/

/-- A small loss `E / √N` in the first moment is a loss `4 E / N` in its square. -/
lemma sq_loss {a a0 e l N E : ℝ} (hN : 0 < N) (h : a0 - e ≤ a) (h0 : 0 ≤ a0) (he : 0 ≤ e) (hE : e ≤ E / √N) (hl : N / 4 ≤ l) (h1 : a0 ^ 2 ≤ l) :
    a0 ^ 2 / l - 4 * E / N ≤ a ^ 2 / l := by
  have hl0 : 0 < l := by linarith
  have hs := sqrt_pos.2 hN
  have hss := mul_self_sqrt hN.le
  have h2 : a0 ^ 2 - 2 * a0 * e ≤ a ^ 2 := by
    rcases le_total e a0 with h3 | h3
    · nlinarith
    · nlinarith [sq_nonneg a]
  have h3 : a0 * √N ≤ 2 * l := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, sq_sqrt hN.le]; nlinarith
  have hE0 : 0 ≤ E := by
    have := he.trans hE; rw [le_div_iff₀ hs] at this; linarith
  have h4 : 2 * a0 * e / l ≤ 4 * E / N := by
    rw [div_le_div_iff₀ hl0 hN]
    calc 2 * a0 * e * N ≤ 2 * a0 * (E / √N) * N := by gcongr
      _ = 2 * E * (a0 * √N) := by nth_rw 2 [← hss]; field_simp
      _ ≤ 2 * E * (2 * l) := by gcongr
      _ = _ := by ring
  have h5 := div_le_div_of_nonneg_right h2 hl0.le
  rw [sub_div] at h5
  linarith

/-- From `√N a ≥ c` to `a^2 ≥ c^2 / N`. -/
lemma sq_from_root {a c N : ℝ} (hN : 0 < N) (hc : 0 ≤ c) (h : c ≤ √N * a) : c ^ 2 / N ≤ a ^ 2 := by
  have h1 := pow_le_pow_left₀ hc h 2
  rw [mul_pow, sq_sqrt hN.le] at h1
  rw [div_le_iff₀ hN]; linarith

/-- The first two terms in case I. -/
lemma two_terms {h σ ε : ℝ} (hσ : 0 < σ) (hσ' : σ ^ 2 ≤ 18 / 25) (h1 : σ / √2 ≤ h) (h2 : h ≤ 2 * σ) (hε : 0 ≤ ε) :
    -(1 / 50) - 4 * ε ≤ 2 * h - σ ^ 2 - 1 / 2 + (max (h - σ ^ 2 - ε * σ) 0) ^ 2 / σ ^ 2 := by
  have h2p : (0 : ℝ) < √2 := by positivity
  have h22 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h1' : √2 * σ ≤ 2 * h := by
    rw [div_le_iff₀ h2p] at h1; nlinarith
  rcases le_total (σ ^ 2) h with hc | hc
  · set x := (h - σ ^ 2) / σ with hx
    have hx0 : 0 ≤ x := by rw [hx]; exact div_nonneg (by linarith) hσ.le
    have hx2 : x ≤ 2 := by rw [hx, div_le_iff₀ hσ]; nlinarith
    have e1 : h - σ ^ 2 = x * σ := by rw [hx]; field_simp
    have e2 : h - σ ^ 2 - ε * σ = (x - ε) * σ := by rw [e1]; ring
    have h3 : x ^ 2 - 4 * ε ≤ (max (h - σ ^ 2 - ε * σ) 0) ^ 2 / σ ^ 2 := by
      rw [le_div_iff₀ (by positivity), e2]
      rcases le_total 0 (x - ε) with h4 | h4
      · rw [max_eq_left (mul_nonneg h4 hσ.le), mul_pow]
        gcongr; nlinarith
      · rw [max_eq_right (mul_nonpos_of_nonpos_of_nonneg h4 hσ.le)]
        have : x ^ 2 - 4 * ε ≤ 0 := by nlinarith
        nlinarith [mul_nonneg (neg_nonneg.2 this) (sq_nonneg σ)]
    have h4 : 1 / 2 ≤ 2 * h - σ ^ 2 + x ^ 2 := by
      have e3 : h = σ * (x + σ) := by linarith [e1, sq σ, mul_comm x σ, mul_add σ x σ]
      have h5 : 2 * h - σ ^ 2 + x ^ 2 = (x + σ) ^ 2 := by rw [e3]; ring
      have h6 : √2 ≤ 2 * (x + σ) := by
        rw [e3] at h1'
        refine le_of_mul_le_mul_right (a := σ) ?_ hσ; linarith
      rw [h5]; nlinarith
    linarith
  · have h3 : 0 ≤ (max (h - σ ^ 2 - ε * σ) 0) ^ 2 / σ ^ 2 := by positivity
    have a1 : 1 ≤ √2 * σ := by nlinarith
    have a2 : √2 * σ ≤ 6 / 5 := by
      refine le_of_sq_le_sq ?_ (by norm_num)
      rw [mul_pow, h22]; linarith
    have a3 : (√2 * σ) ^ 2 = 2 * σ ^ 2 := by rw [mul_pow, h22]
    nlinarith

/-- Loss in the second term of case I. -/
lemma second_loss {z g σ c N : ℝ} (hN : 0 < N) (hσ : 0 < σ) (hc : 0 ≤ c) (hg : g ≤ 2 * σ) (h : k0 * g - c * σ ≤ √N * z) :
    (k0 ^ 2 * ((max g 0) ^ 2 / σ ^ 2) - 4 * c) / N ≤ z ^ 2 / σ ^ 2 := by
  have hk := k0_pos
  have hk1 : k0 ≤ 1 := by
    rw [k0, sqrt_le_left zero_le_one, one_pow, div_le_one pi_pos]; linarith [pi_gt_three]
  have h1 : (k0 * max g 0) ^ 2 - 4 * c * σ ^ 2 ≤ (√N * z) ^ 2 := by
    rcases le_total g 0 with h2 | h2
    · rw [max_eq_right h2]; nlinarith [sq_nonneg (√N * z), mul_nonneg hc (sq_nonneg σ)]
    · rw [max_eq_left h2]
      have h3 : k0 * g ≤ 2 * σ := by nlinarith
      have h4 : 0 ≤ k0 * g := by positivity
      have h5 : k0 * g * (c * σ) ≤ 2 * σ * (c * σ) := by gcongr
      rcases le_total (c * σ) (k0 * g) with h6 | h6
      · have := pow_le_pow_left₀ (by linarith) h 2; nlinarith [sq_nonneg (c * σ)]
      · nlinarith [sq_nonneg (√N * z)]
  rw [mul_pow, mul_pow, sq_sqrt hN.le] at h1
  rw [div_le_div_iff₀ hN (by positivity)]
  have : (k0 ^ 2 * ((max g 0) ^ 2 / σ ^ 2) - 4 * c) * σ ^ 2 = k0 ^ 2 * (max g 0) ^ 2 - 4 * c * σ ^ 2 := by field_simp
  rw [this]; linarith

end Halfspace
