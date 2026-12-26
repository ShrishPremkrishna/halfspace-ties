import Half.YaIntegral
import Half.YaPair

/-! # A uniform lower bound for the Fourier weight on the ordinary cube -/

namespace Halfspace.Y
open Real Finset
variable {n : ℕ} {a : Fin n → ℝ} {i j : Fin n}

lemma radius_lower {x y : ℝ} (h : y ^ 2 * (8 + 8 * x ^ 2 + 3 * x ^ 4) * 3.1416 ≤ 2 * (8 + 4 * x ^ 2)) :
    y ≤ radius x := by
  refine le_sqrt_of_sq_le ?_
  rw [le_div_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ pi_pos]
  exact (mul_le_mul_of_nonneg_left pi_lt_d4.le (by positivity)).trans h

lemma pair_numeric {x y l t : ℝ} (hx : x ≤ 0.74) (hy : y ≤ 0.74)
    (hl : l ≤ x) (ht : t ≤ y) (hq : x + y ≤ 1)
    (hn : 8 * (0.74 - (l + t) / 2) ^ 2 ≤ 1 - 2*l*t) :
    0.74 ≤ (x + y) / 2 + √(1 - 2*x*y) / (2 * √2) := by
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  apply le_sqrt_of_sq_le
  rw [mul_pow, mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h1 := mul_nonneg (sub_nonneg.mpr hl)
    (show 0 ≤ 5.92 - 2 * ((x+y) + (l+y)) - 2*y by linarith)
  have h2 := mul_nonneg (sub_nonneg.mpr ht)
    (show 0 ≤ 5.92 - 2 * ((l+y) + (l+t)) - 2*l by linarith)
  linarith

lemma integral_split (ha : ∑ i, a i ^ 2 = 1) (hd : ∀ i, |a i| < 1)
    {H L U : ℝ} (hi : |a i| ≤ H) (hL : L ≤ radius H)
    (hU : ∀ j, j ≠ i → U ≤ radius |a j|) (hLU : L ≤ U) :
    H ^ 2 * L + (1 - H ^ 2) * U ≤ Ex (fun x => |lin a x|) := by
  refine le_trans ?_ (cube_integral a ha hd)
  have he : a i ^ 2 + ∑ j ∈ univ.erase i, a j ^ 2 = 1 := by
    rw [← ha]; exact add_sum_erase _ _ (mem_univ i)
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at h1
  rw [← add_sum_erase univ _ (mem_univ i)]
  calc _ ≤ a i ^ 2 * L + (∑ j ∈ univ.erase i, a j ^ 2) * U := by
          linarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hLU),
            congrArg (fun x => x * U) he]
    _ ≤ _ := by
      rw [sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hL.trans (radius_le (abs_nonneg _) hi)) (sq_nonneg _))
        (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hU j (ne_of_mem_erase hj)) (sq_nonneg _))

lemma cube_row (ha : ∑ i, a i ^ 2 = 1) (hd : ∀ i, |a i| < 1)
    (hij : i ≠ j) (hj : ∀ m, m ≠ i → |a m| ≤ |a j|) (hi : |a i| ≤ 0.74)
    (hq : |a i| + |a j| ≤ 1) {l H t L U : ℝ} (hl : l ≤ |a i|) (hh : |a i| ≤ H)
    (hL : L ≤ radius H) (hU : U ≤ radius t) (hLU : L ≤ U)
    (hr : 0.74 ≤ H ^ 2 * L + (1 - H ^ 2) * U)
    (hp : 8 * (0.74 - (l + t) / 2) ^ 2 ≤ 1 - 2*l*t) (hj' : |a j| ≤ 0.74) :
    0.74 ≤ Ex (fun x => |lin a x|) := by
  rcases le_total |a j| t with ht | ht
  · exact hr.trans (integral_split ha hd hh hL
      (fun m hm => hU.trans (radius_le (abs_nonneg _) ((hj m hm).trans ht))) hLU)
  · exact (pair_numeric hi hj' hl ht hq hp).trans (pair_moment a (by rw [dot_self_eq, ha]) hij)

lemma cube_unit (ha : ∑ i, a i ^ 2 = 1) (hf : ∀ x, lin a x ≠ 0) : 0.74 ^ 2 ≤ W a := by
  have doneM : 0.74 ≤ Ex (fun x => |lin a x|) → 0.74 ^ 2 ≤ W a :=
    fun h => (pow_le_pow_left₀ (by norm_num) h 2).trans (W_ge_abs a ha)
  obtain ⟨A, -, hm, ⟨i, hi⟩, -, -⟩ := exists_max a ha
  rcases le_total 0.74 A with h | h
  · exact doneM ((h.trans hi.ge).trans (abs_le_first a i))
  have hd : ∀ j, |a j| < 1 := fun j => by linarith [hm j]
  have he : (univ.erase i).Nonempty := by
    by_contra! h0
    have h1 := add_sum_erase univ (fun j => a j ^ 2) (mem_univ i)
    rw [h0, sum_empty, ha, ← sq_abs (a i), hi] at h1
    nlinarith [abs_nonneg (a i)]
  obtain ⟨j, hj, hj'⟩ := exists_max_image (univ.erase i) (fun m => |a m|) he
  have hij := (ne_of_mem_erase hj).symm
  have hmax : ∀ m, m ≠ i → |a m| ≤ |a j| := fun m hmi => hj' m (mem_erase.mpr ⟨hmi, mem_univ _⟩)
  rcases le_total 1 (|a i| + |a j|) with hq | hq
  · obtain ⟨u, hu, hu', -⟩ := oriented_pair a hij
    exact le_trans (by norm_num) (pair_weight (by rw [dot_self_eq, ha]) hf hu (by linarith))
  apply doneM
  rcases le_total A 0.5 with h5 | h5
  · have hl : 0.74 ≤ radius 0.5 := radius_lower (by norm_num)
    exact le_trans (by norm_num) (integral_split ha hd (hi.le.trans h5) hl
      (fun m _ => hl.trans (radius_le (abs_nonneg _) ((hm m).trans h5))) le_rfl)
  rcases le_total A 0.64 with h6 | h6
  · exact cube_row ha hd hij hmax (hi.le.trans h) hq (l := 0.5) (H := 0.64) (t := 0.47) (L := 0.7217) (U := 0.7552)
      (by linarith) (by linarith) (radius_lower (by norm_num)) (radius_lower (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ((hm j).trans h)
  rcases le_total A 0.7 with h7 | h7
  · exact cube_row ha hd hij hmax (hi.le.trans h) hq (l := 0.64) (H := 0.7) (t := 0.27) (L := 0.7082) (U := 0.7834)
      (by linarith) (by linarith) (radius_lower (by norm_num)) (radius_lower (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) ((hm j).trans h)
  exact cube_row ha hd hij hmax (hi.le.trans h) hq (l := 0.7) (H := 0.74) (t := 0.16) (L := 0.6989) (U := 0.7927)
    (by linarith) (by linarith) (radius_lower (by norm_num)) (radius_lower (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) ((hm j).trans h)

theorem cube_bound (v : Fin n → ℝ) (hf : ∀ x, lin v x ≠ 0) : 0.74 ^ 2 ≤ W v := by
  have hn : v ≠ 0 := by
    intro h
    have := hf (fun _ => true)
    simp [h] at this
  have hp := inv_pos.mpr (hat_pos hn)
  rw [← W_smul v hp]
  exact cube_unit ((dot_self_eq (hat v)).symm.trans (hat_self hn))
    (fun x => by rw [lin_smul]; exact mul_ne_zero hp.ne' (hf x))

end Halfspace.Y
