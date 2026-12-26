import Half.XbHalf

/-! # The two masks on the tie levels -/

namespace Halfspace.X
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {p : Fin 2} {d : ℝ} {A : Finset (Fin n)} {U v : Fin n → ℝ}

lemma expand_grid (h : Profile k p d) (B : ℤ → Cube n → ℝ) (G : Cube n → ℝ)
    (he : ∀ (x : Cube n) (j : ℤ), lin (kr k) x = j → G x = B j x)
    (hz : ∀ (x : Cube n) (j : ℤ), 22 < |(j : ℝ)| → B j x = 0) :
    Ex G / P k = ∑ j ∈ grid p, E k j (B j) := by
  simp only [E, ← sum_div, ← Ex_sum]
  congr 1
  refine Ex_congr fun x => ?_
  obtain ⟨l,hl,hp⟩ := int_level h x
  rw [he x l hl]
  simp only [level, hl, Int.cast_inj, mul_ite, mul_one, mul_zero, sum_ite_eq]
  split_ifs with hi
  · rfl
  · apply hz
    have hh : (22:ℤ) < |l| := by simp only [grid, mem_filter, mem_Icc] at hi; rw [lt_abs]; omega
    exact_mod_cast hh

def hit (j : ℤ) (y : ℝ) : ℝ := if (j:ℝ) + y = 0 then 1 else 0

lemma hit_sum (p : Fin 2) {l : ℤ} (hl : |l| ≤ 22) :
    ∑ j ∈ grid p, hit j l = if l % 2 = ((p:ℕ):ℤ) then 1 else 0 := by
  have hi (j : ℤ) : hit j l = if j = -l then 1 else 0 := by
    simp only [hit, ← Int.cast_add, Int.cast_eq_zero, eq_neg_iff_add_eq_zero]
  simp only [hi, sum_ite_eq', grid, mem_filter, mem_Icc]
  have := abs_le.mp hl
  split_ifs <;> first | rfl | omega

lemma half_slope_sum (hu : IsHalf A U) (ha : Even A.card) (h₄ : A.card ≤ 44) (p : Fin 2)
    (x : Cube n) : ∑ j ∈ grid p, slope j (lin U x) = lin U x := by
  obtain ⟨ν,-,h⟩ := half_vals hu ha p
  obtain ⟨l,hl,-,-⟩ := h x
  have hh := half_range hu h₄ x
  rw [hl] at hh ⊢
  exact grid_int p l 22 (by norm_num; exact_mod_cast hh)

lemma slope_grid (h : Narrow k p d) (hu : IsHalf A U) (ha : Even A.card) (h₄ : A.card ≤ 44) (hv : dot v v = 1) :
    |(Ex (fun x => Real.sign (lin (kr k+U) x) * lin v x) / P k -
      Ex (fun x => Real.sign (lin (kr k) x) * lin v x) / P k) -
      E k p.val (fun x => lin U x * lin v x)| ≤ 132*(2*40*z k) := by
  let B := fun (j : ℤ) (x : Cube n) => slope j (lin U x) * lin v x
  have hs (j : ℤ) (_ : j ∈ grid p) : Step k (B j) (2*40) := by
    have hd := scaled_mask hu h₄ (slope j) (show (0:ℝ) < 2 by norm_num) (fun y _ => slope_abs _ y)
    apply scaled_step (by norm_num : (0:ℝ) < 2)
    simpa only [B, div_mul_eq_mul_div] using simple_step h hv.le hd h₄ test_id (by norm_num)
  have he (x : Cube n) (j : ℤ) (hj : lin (kr k) x = j) :
      Real.sign (lin (kr k+U) x) * lin v x - Real.sign (lin (kr k) x) * lin v x = B j x := by
    rw [lin_add, hj]; unfold B slope; ring
  have hz (x : Cube n) (j : ℤ) (hj : 22 < |(j:ℝ)|) : B j x = 0 := by
    simp only [B, slope, sign_same ((half_range hu h₄ x).trans_lt hj), sub_self, zero_mul]
  have hh := grid_move h.toProfile B (by norm_num) hs
  rw [← sub_div, ← Ex_sub, expand_grid h.toProfile B _ he hz]
  simpa only [B, ← sum_mul, half_slope_sum hu ha h₄ p] using hh

lemma half_corr (h : Narrow k p d) (he : Estimates k p d) (hu : IsHalf A U)
    (ha : Even A.card) (h₄ : A.card ≤ 44) (hv : dot v v = 1) (ho : dot v (kr k + U) = 0) :
    |Ex (fun x => Real.sign (lin (kr k + U) x) * lin v x) / P k| ≤ 0.002 := by
  rw [dot_add_right, dot_comm v (kr k), dot_comm v U] at ho
  have hv' : |dot (kr k) v| ≤ 4 := by
    have hh := abs_dot_le U v
    rw [hv, sqrt_one, mul_one] at hh
    rw [show dot (kr k) v = -dot U v by linarith, abs_neg]
    exact hh.trans (half_norm hu h₄)
  have hm := scaled_mask hu h₄ (fun y => y) (show (0:ℝ) < 22 by norm_num) (fun _ hy => hy)
  have ht := transfer_id h hv.le hv' hm h₄
  simp only [div_mul_eq_mul_div] at ht
  have hh := scaled_transfer (p := p) (B := fun x => lin U x * lin v x) (by norm_num : (0:ℝ) < 22) ht
  rw [Ex_lin_mul] at hh
  have h₁ := abs_le.mp (slope_grid h hu ha h₄ hv)
  have h₂ := abs_le.mp (narrow_corr h he v hv)
  have h₃ := abs_le.mp hh
  rw [abs_le]; constructor <;> linarith [h.tiny]

end
end Halfspace.X
