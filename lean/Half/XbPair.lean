import Half.CaseI

/-! # Quantitative stability near a signed pair -/

namespace Halfspace.X
open Real Finset
noncomputable section
variable {n : ℕ}

/-- The fourth moment argument of Szarek stability, stopping at the
two largest coordinates and retaining their joint constraint. -/
lemma big_pair (v : Fin n → ℝ) (hv : dot v v = 1)
    (hm' : (Ex fun x => |lin v x|)^2 ≤ 0.50037) :
    ∃ u, IsPair u ∧ 1.14 < dot v u := by
  let d : ℝ := 0.084
  have d0 : 0 < d := by unfold d; norm_num
  have hm : Ex (fun x => |lin v x|) ≤ 1 / √2 + d ^ 2 / 26 := by
    have h : (1 / √2)^2 = 1 / 2 := by rw [div_pow, sq_sqrt (by norm_num)]; norm_num
    have h' : 0.7071 ≤ 1 / √2 := by nlinarith [show (0:ℝ) < 1 / √2 by positivity]
    unfold d; nlinarith
  set m := Ex (fun x => |lin v x|) with hmd
  set q := ∑ i, v i ^ 4 with hq
  have s2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h1 : (2 * q - 1) ^ 2 ≤ 4 * d ^ 2 := by
    have h2 := Ex_cs (fun x => √|lin v x| * (|lin v x| - √2)) fun x => √|lin v x| * (|lin v x| * (|lin v x| + √2))
    have e1 : ∀ x, √|lin v x| * (|lin v x| - √2) * (√|lin v x| * (|lin v x| * (|lin v x| + √2))) = lin v x ^ 4 - 2 * lin v x ^ 2 := fun x => by
      have h3 := mul_self_sqrt (abs_nonneg (lin v x))
      have h4 := sq_abs (lin v x)
      calc _ = (√|lin v x| * √|lin v x|) * (|lin v x| * (|lin v x| ^ 2 - √2 ^ 2)) := by ring
        _ = |lin v x| ^ 2 * (|lin v x| ^ 2 - 2) := by rw [h3, s2]; ring
        _ = _ := by rw [h4]; ring
    have e2 : ∀ x, (√|lin v x| * (|lin v x| - √2)) ^ 2 = |lin v x| * (|lin v x| - √2) ^ 2 := fun x => by
      rw [mul_pow, sq_sqrt (abs_nonneg _)]
    have e3 : ∀ x, (√|lin v x| * (|lin v x| * (|lin v x| + √2))) ^ 2 ≤ lin v x ^ 6 + 3 * lin v x ^ 4 + 2 * lin v x ^ 2 := fun x => by
      rw [mul_pow, sq_sqrt (abs_nonneg _)]
      have h4 := sq_abs (lin v x)
      have h6 : lin v x ^ 6 = |lin v x| ^ 6 := by rw [show 6 = 2 * 3 from rfl, pow_mul, pow_mul, h4]
      have h5 : lin v x ^ 4 = |lin v x| ^ 4 := by rw [show 4 = 2 * 2 from rfl, pow_mul, pow_mul, h4]
      rw [h6, h5, ← h4]
      set y := |lin v x|
      have y0 : 0 ≤ y := abs_nonneg _
      have h7 : (y + √2) ^ 2 ≤ 2 * (y ^ 2 + 2) := by nlinarith [sq_nonneg (y - √2)]
      have h8 : y ^ 3 * (y + √2) ^ 2 ≤ y ^ 3 * (2 * (y ^ 2 + 2)) := mul_le_mul_of_nonneg_left h7 (by positivity)
      nlinarith [sq_nonneg (y ^ 3 - y ^ 2), sq_nonneg (y ^ 2 - y)]
    rw [Ex_congr e1, Ex_congr e2, Ex_sub, Ex_mul_left, Ex_four, Ex_sq, hv] at h2
    have h3 : Ex (fun x => (√|lin v x| * (|lin v x| * (|lin v x| + √2))) ^ 2) ≤ 26 := by
      refine (Ex_mono e3).trans ?_
      rw [Ex_add, Ex_add, Ex_mul_left, Ex_mul_left, Ex_four, Ex_sq, hv]
      have := Ex_six_le v
      rw [hv] at this
      have q0 : 0 ≤ q := sum_nonneg fun i _ => by positivity
      linarith
    have h4 : Ex (fun x => |lin v x| * (|lin v x| - √2) ^ 2) ≤ 4 * (d ^ 2 / 26) := (szarek_excess v hv).trans (by linarith)
    have h5 := h2.trans (mul_le_mul h4 h3 (Ex_nonneg fun x => sq_nonneg _) (by positivity))
    calc _ = (3 * 1 ^ 2 - 2 * ∑ i, v i ^ 4 - 2 * 1) ^ 2 := by rw [← hq]; ring
      _ ≤ _ := h5
      _ = _ := by ring
  obtain ⟨q1, q2⟩ := abs_le.1 (abs_le_of_sq_le_sq (show (2 * q - 1) ^ 2 ≤ (2 * d) ^ 2 by linarith [h1, mul_pow 2 d 2]) (by linarith))
  have hv' : ∑ i, v i ^ 2 = 1 := by rw [← dot_self_eq, hv]
  -- the largest entry
  have ne : (univ : Finset (Fin n)).Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h; rw [h, sum_empty] at hv'; norm_num at hv'
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => v i ^ 2) ne
  set A := v i ^ 2 with hA
  have A0 : 0 ≤ A := sq_nonneg _
  have a1 : q ≤ A := by
    calc _ ≤ ∑ j, A * v j ^ 2 := sum_le_sum fun j _ => by
          have := mul_le_mul_of_nonneg_right (hi j (mem_univ j)) (sq_nonneg (v j)); nlinarith
      _ = A := by rw [← mul_sum, hv', mul_one]
  have a2 : A ≤ 0.50037 := by
    have h3 := pow_le_pow_left₀ (abs_nonneg _) (abs_le_first v i) 2
    rw [sq_abs] at h3
    exact h3.trans hm'
  -- the second one
  have hsum : A + ∑ j ∈ univ.erase i, v j ^ 2 = 1 := by rw [← hv']; exact add_sum_erase univ (fun j => v j ^ 2) (mem_univ i)
  have hsum4 : A ^ 2 + ∑ j ∈ univ.erase i, v j ^ 4 = q := by
    rw [hq, ← add_sum_erase univ (fun j => v j ^ 4) (mem_univ i), hA]; ring
  have ne2 : (univ.erase i).Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h; rw [h, sum_empty] at hsum; linarith
  obtain ⟨j, hj, hj'⟩ := exists_max_image (univ.erase i) (fun i => v i ^ 2) ne2
  set B := v j ^ 2 with hB
  have B0 : 0 ≤ B := sq_nonneg _
  have b1 : q - A ^ 2 ≤ B * (1 - A) := by
    have : ∑ l ∈ univ.erase i, v l ^ 4 ≤ ∑ l ∈ univ.erase i, B * v l ^ 2 := sum_le_sum fun l hl => by
      have := mul_le_mul_of_nonneg_right (hj' l hl) (sq_nonneg (v l)); nlinarith
    rw [← mul_sum] at this
    have e : ∑ l ∈ univ.erase i, v l ^ 2 = 1 - A := by linarith
    rw [e] at this; linarith
  have hq' : 0.416 ≤ A := by unfold d at q1; linarith
  have hb : 0.25 < B := by
    by_contra! hn
    have hh := mul_le_mul_of_nonneg_right hn (show 0 ≤ 1-A by linarith)
    unfold d at q1
    nlinarith [mul_nonneg (sub_nonneg.mpr hq') (sub_nonneg.mpr a2)]
  have ha : 0.64 < |v i| := by nlinarith [abs_nonneg (v i), sq_abs (v i)]
  have hb' : 0.5 < |v j| := by nlinarith [abs_nonneg (v j), sq_abs (v j)]
  have hij := (ne_of_mem_erase hj).symm
  have sg' : ∀ y : ℝ, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ y * s = |y| := fun y => by
    rcases le_total 0 y with h | h
    · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h, mul_one]⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos h]; ring⟩
  obtain ⟨s, hs, es⟩ := sg' (v i)
  obtain ⟨s', hs', es'⟩ := sg' (v j)
  set u : Fin n → ℝ := fun l => (if l = i then s else 0) + (if l = j then s' else 0) with hu
  have hp : IsPair u := ⟨i, j, s, s', hij, hs, hs', rfl⟩
  refine ⟨u, hp, ?_⟩
  rw [hu, dot_pair, es, es']; linarith

lemma pair_projection (v u : Fin n → ℝ) (hu : IsPair u) (t : ℝ) (ht : dot v u = 2*t) :
    t + 0.35 * √(dot (v - t • u) (v - t • u)) ≤ Ex fun x => |lin v x| := by
  let b := v - t • u
  have hb : dot b u = 0 := by rw [show b = _ from rfl, dot_sub_left, dot_smul_left, hu.dot_self, ht]; ring
  have h₁ : 0.35 * √(dot b b) ≤ Ex (fun x => |lin v x| * (if lin u x = 0 then 1 else 0)) := by
    by_cases h : b = 0
    · rw [h, dot_zero_left, sqrt_zero, mul_zero]
      exact Ex_nonneg fun x => by split <;> positivity
    have ha : 0.35 ≤ 1 / (2 * √2) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    have hh := pair_lower u hu (hat b) (hat_self h) (by rw [hat_dot, hb, mul_zero])
    refine (mul_le_mul_of_nonneg_right (ha.trans hh) (sqrt_nonneg _)).trans (le_of_eq ?_)
    rw [mul_comm, ← Ex_mul_left]
    refine Ex_congr fun x => ?_
    rw [← mul_assoc, ← abs_of_nonneg (sqrt_nonneg (dot b b)), ← abs_mul, ← lin_hat]
    split_ifs with h'
    · simp [b, lin_sub, lin_smul, h']
    · simp
  have h₂ : Ex (fun x => lin v x * lin u x / 2 + |lin v x| * (if lin u x = 0 then 1 else 0))
      ≤ Ex (fun x => |lin v x|) := by
    refine Ex_mono fun x => ?_
    rcases pair_vals hu x with h | h | h
    · simp [h]
    · rw [h, ite_eq_right (by norm_num)]; linarith [le_abs_self (lin v x)]
    · rw [h, ite_eq_right (by norm_num)]; linarith [neg_le_abs (lin v x)]
  rw [Ex_add, Ex_div, Ex_lin_mul, ht] at h₂
  change t + 0.35 * √(dot b b) ≤ _
  linarith

lemma pair_numeric {t r : ℝ} (ht : 0.57 < t) (hr : 0 ≤ r)
    (he : r ^ 2 = 1 - 2*t^2) (h : t + 0.35*r ≤ 0.708) :
    r ^ 2 ≤ (0.015*t)^2 := by
  have hr' : r ≤ 0.6 := by nlinarith
  have hs := pow_le_pow_left₀ (by linarith : 0 ≤ t) (show t ≤ 0.708-0.35*r by linarith) 2
  have hsmall : r < 0.01 := by
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hr')]
  nlinarith

lemma short_even {w : Fin n → ℝ} (hw : dot w w ≠ 0) (hσ : dot w w ≤ 1/2)
    (hd : Delta 0 w < 0.00037) :
    ∃ u t, IsPair u ∧ 0 < t ∧ t ≤ (1/2 : ℝ) ∧ dot (w - t • u) (w - t • u) ≤ (0.015*t)^2 := by
  have h0 : w ≠ 0 := by simpa [dot_self_eq_zero] using hw
  let v := hat w
  have hv : dot v v = 1 := hat_self h0
  have hm : (Ex fun x => |lin v x|)^2 ≤ 0.50037 := by
    have h := (even_small w hw hσ).trans_lt hd
    have he : Ex (fun x => |lin w x|) = √(dot w w) * Ex (fun x => |lin v x|) := by
      rw [← Ex_mul_left]
      exact Ex_congr fun x => by rw [lin_hat w x, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    rw [he, mul_pow, sq_sqrt (dot_self_nonneg _), mul_div_cancel_left₀ _ hw] at h
    linarith
  obtain ⟨u, hu, he⟩ := big_pair v hv hm
  let t := dot v u / 2
  have ht : dot v u = 2*t := by unfold t; ring
  have ht' : 0.57 < t := by linarith
  let b := v - t • u
  have hb : dot b b = 1 - 2*t^2 := by
    unfold b; rw [dot_sub_self, dot_smul_left, dot_smul_right, dot_smul_right, hu.dot_self, ht, hv]; ring
  have hr := sq_sqrt (dot_self_nonneg b)
  have hp : t + 0.35 * √(dot b b) ≤ 0.708 :=
    (pair_projection v u hu t ht).trans (by nlinarith)
  have hh := pair_numeric ht' (sqrt_nonneg _) (hr.trans hb) hp
  rw [hr] at hh
  have hs := hat_pos h0
  refine ⟨u, √(dot w w) * t, hu, mul_pos hs (by linarith), ?_, ?_⟩
  · apply (abs_le_of_sq_le_sq' _ (by norm_num : (0:ℝ) ≤ 1/2)).2
    rw [mul_pow, sq_sqrt (dot_self_nonneg _)]
    nlinarith [dot_self_nonneg b, mul_le_mul_of_nonneg_right hσ (sq_nonneg t)]
  · have e : w - (√(dot w w) * t) • u = √(dot w w) • b := by
      unfold b v hat
      rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    rw [e, dot_smul_left, dot_smul_right]
    linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg (√(dot w w)))]

end
end Halfspace.X
