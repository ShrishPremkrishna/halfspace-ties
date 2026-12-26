import Half.XbHinge

/-! # The first moment at a half-integer perturbation -/

namespace Halfspace.X
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {p : Fin 2} {d : ℝ} {A : Finset (Fin n)} {U : Fin n → ℝ}

lemma half_range (hu : IsHalf A U) (ha : A.card ≤ 44) (x : Cube n) : |lin U x| ≤ 22 := by
  refine (lin_abs_le U x).trans ?_
  rw [← sum_subset (subset_univ A) (fun i _ hi => by rw [hu.2 i hi, abs_zero])]
  have hi : ∀ i ∈ A, |U i| = 1/2 := fun i hi => by rcases hu.1 i hi with h | h <;> rw [h] <;> norm_num
  rw [sum_congr rfl hi, sum_const, nsmul_eq_mul]
  have hh : (A.card:ℝ) ≤ 44 := by exact_mod_cast ha
  linarith

lemma half_norm (hu : IsHalf A U) (ha : A.card ≤ 44) : √(dot U U) ≤ 4 := by
  have hh : (A.card:ℝ) ≤ 44 := by exact_mod_cast ha
  rw [half_dot hu, sqrt_le_iff]; constructor <;> linarith

lemma scaled_mask {M : ℝ} (hu : IsHalf A U) (ha : A.card ≤ 44)
    (f : ℝ → ℝ) (hm : 0 < M) (hf : ∀ y, |y| ≤ 22 → |f y| ≤ M) :
    Mask A (fun x => f (lin U x) / M) := by
  refine ⟨fun x y h => by rw [lin_dep hu.2 h], fun x => ?_⟩
  rw [abs_div, abs_of_pos hm, div_le_one hm]
  exact hf _ (half_range hu ha x)

lemma scaled_step {M : ℝ} {B : Cube n → ℝ} (hm : 0 < M)
    (hs : Step k (fun x => B x / M) 40) : Step k B (M*40) := by
  intro j
  have h := hs j
  simp only [E, div_mul_eq_mul_div, Ex_div, div_right_comm _ M (P k)] at h
  rw [← sub_div, abs_div, abs_of_pos hm, div_le_iff₀ hm] at h
  unfold E; exact h.trans (le_of_eq (by ring))

lemma scaled_transfer {M : ℝ} {B : Cube n → ℝ} (hm : 0 < M)
    (hs : |E k p.val (fun x => B x / M) - Ex (fun x => B x / M)| ≤ 0.000035) :
    |E k p.val B - Ex B| ≤ M*0.000035 := by
  simp only [E, div_mul_eq_mul_div, Ex_div, div_right_comm _ M (P k)] at hs
  rw [← sub_div, abs_div, abs_of_pos hm, div_le_iff₀ hm] at hs
  unfold E; exact hs.trans (mul_comm _ _).le

lemma half_meanH (hu : IsHalf A U) (ha : Even A.card) (h₂ : 2 ≤ A.card) (p : Fin 2) :
    Ex (fun x => H p (lin U x)) = dot U U / 2 + ep p - 1/12 := by
  obtain ⟨ν,hν,h⟩ := half_vals hu ha p
  have hi (x : Cube n) : sd p (lin U x) ^ 2 = if ∏ i ∈ A, sg (x i) = ν then (1:ℝ) else 0 := by
    obtain ⟨y,hy,-,he⟩ := h x
    rw [hy, sd_int]; simp only [he]
  have he := Ex_congr (fun x => sd_sq_H p (lin U x))
  simp only [Ex_mul_left, Ex_sub, Ex_add, Ex_sq, Ex_const, hi, prod_sg_half
    (show A.Nonempty from card_pos.mp (by omega)) hν] at he
  unfold ep; split_ifs at he ⊢ <;> linarith

lemma half_hinge (h : Narrow k p d) (hu : IsHalf A U) (ha : Even A.card) (h₂ : 2 ≤ A.card) (h₄ : A.card ≤ 44) :
    dot U U / 2 + ep p - 1/12 - 0.01 ≤
    Ex (fun x => |lin (kr k + U) x| - |lin (kr k) x| - Real.sign (lin (kr k) x) * lin U x) / P k := by
  have hstep (j : ℤ) (_ : j ∈ grid p) : Step k (fun x => hinge j (lin U x)) (44*40) := by
    have hd := scaled_mask hu h₄ (hinge j) (show (0:ℝ) < 44 by norm_num) (fun y hy => by
      have hh := hinge_lip j y 0
      rw [hinge_zero, sub_zero, sub_zero] at hh
      linarith)
    apply scaled_step (by norm_num : (0:ℝ) < 44)
    simpa only [mul_one] using simple_step (v := 0) h (by simp) hd h₄ test_one (by norm_num)
  have hh := (abs_le.mp (grid_move h.toProfile _ (by norm_num) hstep)).1
  have hH (x : Cube n) : H p (lin U x) ≤ total p (lin U x) := by
    simpa [not_lt.mpr (half_range hu h₄ x)] using total_lower p (lin U x)
  have hE := E_mono (j := p.val) h.pos hH
  have hM := scaled_mask hu h₄ (H p) (show (0:ℝ) < 264 by norm_num) (fun y hy => by
    have h₁ := sd_sq_H p y
    have h₂' := pow_le_pow_left₀ (sd_nonneg p y) (sd_le_one p y) 2
    have h₃ := pow_le_pow_left₀ (abs_nonneg y) hy 2
    rw [sq_abs] at h₃
    rw [abs_le]; split_ifs at h₁ <;> constructor <;> linarith [sq_nonneg y, sq_nonneg (sd p y)])
  have ht := scaled_transfer (p := p) (B := fun x => H p (lin U x)) (by norm_num : (0:ℝ) < 264) (transfer_one h hM h₄)
  rw [half_meanH hu ha h₂] at ht
  unfold total at hE
  refine le_trans ?_ (sum_hinge_le h.toProfile U)
  linarith [(abs_le.mp ht).1, h.tiny]

lemma narrow_corr (h : Narrow k p d) (he : Estimates k p d) (v : Fin n → ℝ) (hv : dot v v = 1) :
    |Ex (fun x => Real.sign (lin (kr k) x) * lin v x) / P k - dot (kr k) v| ≤ 0.00002 := by
  have ht : √(theta k) ≤ 1.02 := sqrt_le_iff.mpr ⟨by norm_num, by linarith [h.flat]⟩
  have hd := d_nonneg h.toProfile
  have h' := mul_le_mul h.max ht (sqrt_nonneg _) (by norm_num)
  refine (he.corr v hv).trans ?_
  split_ifs <;> linarith [h.tiny]

lemma half_first (h : Narrow k p d) (he : Estimates k p d) (hu : IsHalf A U)
    (ha : Even A.card) (h₂ : 2 ≤ A.card) (h₄ : A.card ≤ 44) :
    N k + dot (kr k) U + dot U U / 2 - 0.011 ≤ Ex (fun x => |lin (kr k + U) x|) / P k := by
  have hn : U ≠ 0 := by
    have ht := half_dot hu
    have hh : (2:ℝ) ≤ A.card := by exact_mod_cast h₂
    intro he; rw [he,dot_zero_left] at ht; linarith
  have hs := hat_pos hn
  have h1 : dot (kr k) U - 0.00008 ≤ Ex (fun x => Real.sign (lin (kr k) x) * lin U x) / P k := by
    have hh := (abs_le.mp (narrow_corr h he _ (hat_self hn))).1
    have ht := mul_le_mul_of_nonneg_left hh hs.le
    have eq : √(dot U U) * dot (kr k) (hat U) = dot (kr k) U := by
      rw [dot_comm (kr k) (hat U), hat_dot, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul, dot_comm]
    rw [mul_sub, eq] at ht
    have he' (x : Cube n) : Real.sign (lin (kr k) x) * lin U x =
        √(dot U U) * (Real.sign (lin (kr k) x) * lin (hat U) x) := by rw [lin_hat U x]; ring
    rw [Ex_congr he', Ex_mul_left, mul_div_assoc]
    linarith [half_norm hu h₄]
  have hh := half_hinge h hu ha h₂ h₄
  rw [Ex_sub, Ex_sub, sub_div, sub_div] at hh
  linarith [theta_ge h.toProfile, he.first]

end
end Halfspace.X
