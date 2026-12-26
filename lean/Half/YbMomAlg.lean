import Half.YbScalar

/-! # Scalar consequences of the slice moment identities -/

namespace Halfspace.Y
open Real Finset
noncomputable section

def m0 (n : ℕ) := √((1-1/((n:ℝ)-1)^2)/2)
def scale (n : ℕ) (U : ℝ) := √(2*(1+2*U/((n:ℝ)-2)))

lemma third_absorb {n U V m t g : ℝ} (hn : 3 ≤ n) (hg : g ≤ 2*n*U/(n-2)*m)
    (ht : t ≤ 2*(U+V)*m + 2/n*g) : t ≤ 2*(V+n*U/(n-2))*m := by
  have hn' : 0 < n-2 := by linarith
  have hn₀ : 0 < n := by linarith
  refine ht.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 2/n))).trans (le_of_eq ?_))
  field_simp; ring

lemma third_pure {n U m t : ℝ} (hn : 3 ≤ n)
    (ht : t ≤ 2*(U+0)*m + 2/n*t) : t ≤ 2*n*U/(n-2)*m := by
  have hn' : 0 < n-2 := by linarith
  have hn₀ : 0 < n := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hn']
  have h := mul_le_mul_of_nonneg_left ht hn₀.le
  rw [mul_add, ← mul_assoc n (2 / n), mul_div_cancel₀ _ hn₀.ne'] at h
  linarith

lemma max_scaled (s t u : ℝ) (hs : 0 ≤ s) (_ht : 0 ≤ t) (hst : t ≤ s) :
    t * max s u ≤ s * max t u := by
  rcases le_total u s with h | h
  · rw [max_eq_left h, mul_comm]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hs
  · rw [max_eq_right h, max_eq_right (hst.trans h)]
    exact mul_le_mul_of_nonneg_right hst (hs.trans h)

lemma max_anticorr (s t u : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (s^2-t^2)*(t*max s u - s*max t u) ≤ 0 := by
  rcases le_total t s with h | h
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (pow_le_pow_left₀ ht h 2))
      (sub_nonpos.mpr (max_scaled s t u hs ht h))
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (pow_le_pow_left₀ hs h 2))
      (sub_nonneg.mpr (max_scaled t s u ht hs h))

lemma fourth_pure {n U t : ℝ} (hn : 4 ≤ n)
    (ht : t ≤ 3*U*(n*U/(n-1)) + 3/n*t - 8*U^2/(n-1)) : t ≤ 3*(n*U/(n-1))^2 := by
  have hn' : 0 < n-1 := by linarith
  have hn₀ : 0 < n := by linarith
  have hn₃ : 0 < n-3 := by linarith
  apply le_of_mul_le_mul_left _ hn₃
  have h := mul_le_mul_of_nonneg_left ht hn₀.le
  field_simp at h ⊢
  apply le_of_mul_le_mul_left _ hn₃
  linarith only [mul_le_mul_of_nonneg_right h hn'.le, mul_nonneg hn₀.le (mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg U))]

lemma scale_pos {n : ℕ} (hn : 4 ≤ n) {U : ℝ} (hu : 0 ≤ U) : 0 < scale n U := by
  have h : 0 < (n:ℝ)-2 := by have : (4:ℝ) ≤ n := by exact_mod_cast hn
                             linarith
  unfold scale; positivity

lemma scale_sq {n : ℕ} (hn : 4 ≤ n) {U : ℝ} (hu : 0 ≤ U) : scale n U ^ 2 = 2*(1+2*U/((n:ℝ)-2)) := by
  have h : 0 < (n:ℝ)-2 := by have : (4:ℝ) ≤ n := by exact_mod_cast hn
                             linarith
  exact sq_sqrt (by positivity)

lemma moment_lower {n : ℕ} (hn : 4 ≤ n) {U V m : ℝ} (hu : 0 ≤ U) (hv : 0 ≤ V) (hm : 0 ≤ m)
    (he : ((n:ℝ)*U/(n-1)+V)^2 ≤ m * (2*(V+n*U/(n-2))*m)) :
    m0 n * √(U+V) ≤ m := by
  have h : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : 0 < (n:ℝ)-1 := by linarith
  have h₂ : 0 < (n:ℝ)-2 := by linarith
  have hh : 0 ≤ (1-1/((n:ℝ)-1)^2)/2 := by
    apply div_nonneg _ (by norm_num)
    rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
  rcases (add_nonneg hu hv).eq_or_lt with h0 | h0
  · rw [← h0,sqrt_zero,mul_zero]; exact hm
  have hd : 0 < 2*(V+n*U/(n-2)) := by
    have h' : U ≤ n*U/(n-2) := by rw [le_div_iff₀ h₂]; linarith
    linarith
  apply (abs_le_of_sq_le_sq' _ hm).2
  rw [mul_pow, m0, sq_sqrt hh, sq_sqrt h0.le]
  apply le_of_mul_le_mul_right _ hd
  calc
    _ ≤ ((n:ℝ)*U/(n-1)+V)^2 := by
      have hid : ((n:ℝ)*U/(n-1)+V)^2 -
          (1-1/((n:ℝ)-1)^2)/2*(U+V)*(2*(V+n*U/(n-2))) = V^2/((n:ℝ)-1)^2 := by
        field_simp; ring
      linarith [show 0 ≤ V^2/((n:ℝ)-1)^2 by positivity]
    _ ≤ _ := he.trans (le_of_eq (by ring))

lemma inverse_alg {n : ℕ} (hn : 4 ≤ n) {U m t M : ℝ} (hu : 0 ≤ U) (hm : m ≤ M)
    (ht : t ≤ scale n U ^ 2*m) :
    t/(scale n U)^3 - 2*((n:ℝ)*U/(n-1)+(1-U))/(scale n U)^2 + m/scale n U ≤
      ((n:ℝ)-1)/n*M^2 - ((n:ℝ)-2)/(2*(n-1)) := by
  have h : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : 0 < (n:ℝ)-1 := by linarith
  have h₂ : 0 < (n:ℝ)-2 := by linarith
  have h₀ : 0 < (n:ℝ) := by linarith
  have hd := scale_pos hn hu
  have hx : 2*((n:ℝ)*U/(n-1)+(1-U))/(scale n U)^2 =
      (n:ℝ)/(n-1)/(scale n U)^2 + ((n:ℝ)-2)/(2*(n-1)) := by
    have he := scale_sq hn hu
    apply (mul_right_cancel₀ (pow_ne_zero 2 hd.ne'))
    rw [add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hd.ne'), div_mul_cancel₀ _ (pow_ne_zero 2 hd.ne'), he]
    field_simp; ring
  have ht' : t/(scale n U)^3 ≤ m/scale n U := by
    rw [div_le_div_iff₀ (by positivity) hd]
    exact (mul_le_mul_of_nonneg_right ht hd.le).trans (le_of_eq (by ring))
  have hm' := div_le_div_of_nonneg_right hm hd.le
  have hg : 0 ≤ ((n:ℝ)-1)/n*(M-n/(n-1)/scale n U)^2 := by positivity
  have he : ((n:ℝ)-1)/n*(M-n/(n-1)/scale n U)^2 =
      ((n:ℝ)-1)/n*M^2 - 2*M/scale n U + (n:ℝ)/(n-1)/(scale n U)^2 := by field_simp; ring
  rw [he, mul_div_assoc 2 M] at hg
  linarith

end
end Halfspace.Y
