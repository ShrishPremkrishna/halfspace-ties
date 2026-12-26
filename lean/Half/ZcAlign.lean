import Half.ZcPair

/-! # Alignment and the exact central-slice terms of the transverse test -/

namespace Halfspace.Z
open Real Finset X
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {d r t : ℝ} {v u w b : Fin n → ℝ}

def center (k : Fin n → ℤ) (w : Fin n → ℝ) := kr k + (0.5 : ℝ) • w
def pairZero (u : Fin n → ℝ) (x : Cube n) : ℝ := if lin u x = 0 then 1 else 0
def pairSign (u : Fin n → ℝ) (x : Cube n) : ℝ := lin u x / 2

lemma scalar_align {K U α : ℝ} (hK : K = 0 ∨ 2 ≤ K ∨ K ≤ -2)
    (hU : U = 0 ∨ U = 2 ∨ U = -2) (hα : |α| ≤ 0.000012)
    (ht : 0.5 < t) (ht' : t < 0.71) (hr : 0 < r) (hr' : r ≤ 0.821) :
    let W := U - α * K
    let C := K + 0.5 * W
    Aligned C (K + r*t*W) (0.6*r) ∧
    Real.sign C = Real.sign K + (U/2) * (if K = 0 then 1 else 0) ∧
    (C = 0 ↔ K = 0 ∧ U = 0) := by
  dsimp only
  have hy : -2 ≤ U ∧ U ≤ 2 := by rcases hU with e | e | e <;> constructor <;> linarith
  have hc : 0 ≤ r*(t-0.3) := mul_nonneg hr.le (by linarith)
  have hc' : r*(t-0.3) ≤ 0.337 :=
    (mul_le_mul hr' (show t-0.3 ≤ 0.41 by linarith) (by linarith) (by norm_num)).trans (by norm_num)
  have hq : 0.49 ≤ 1 - 0.6*r := by linarith
  rcases hK with e | e | e
  · rw [e, mul_zero, sub_zero, zero_add, zero_add, sign_smul (by norm_num : (0:ℝ) < 0.5),
      sign_pair hU, Real.sign_zero]
    refine ⟨?_, by simp, by norm_num⟩
    rcases hU with h | h | h <;> rw [h] <;> unfold Aligned <;>
      refine ⟨fun _ => ?_,fun _ => ?_,fun _ => ?_⟩ <;> linarith
  · have h0 : 0 < K := by linarith
    have h1 : -(1.001*K) ≤ U-α*K := by
      linarith only [e,hy.1,mul_le_mul_of_nonneg_right (abs_le.mp hα).2 h0.le]
    have h2 : 0 < K + 0.5*(U-α*K) := by linarith only [h0,h1]
    have h3 := mul_le_mul_of_nonneg_left h1 hc
    have h4 := mul_le_mul_of_nonneg_right hc' h0.le
    have h5 := mul_le_mul_of_nonneg_right hq h0.le
    rw [Real.sign_of_pos h2,Real.sign_of_pos h0,ite_eq_right h0.ne']
    exact ⟨⟨by intro; linarith,fun _ => by linarith only [h3,h4,h5,h0],by intro; linarith⟩,
      by ring,by simp [h0.ne',h2.ne']⟩
  · have h0 : K < 0 := by linarith
    have h1 : U-α*K ≤ -(1.001*K) := by
      linarith only [e,hy.2,mul_le_mul_of_nonpos_right (abs_le.mp hα).2 h0.le]
    have h2 : K + 0.5*(U-α*K) < 0 := by linarith only [h0,h1]
    have h3 := mul_le_mul_of_nonneg_left h1 hc
    have h4 := mul_le_mul_of_nonpos_right hc' h0.le
    have h5 := mul_le_mul_of_nonpos_right hq h0.le
    rw [Real.sign_of_neg h2,Real.sign_of_neg h0,ite_eq_right h0.ne]
    exact ⟨⟨by intro; linarith,by intro; linarith,fun _ => by linarith only [h3,h4,h5,h0]⟩,
      by ring,by simp [h0.ne,h2.ne]⟩

lemma Projection.align (q : Projection k v u w b t) (h : Base k 0 d)
    (hr : 0 < r) (hr' : r ≤ 0.821) (x : Cube n) :
    Aligned (lin (center k w) x) (lin (kr k) x + r*t*lin w x) (0.6*r) ∧
    Real.sign (lin (center k w) x) = Real.sign (lin (kr k) x) + pairSign u x * level k 0 x ∧
    (lin (center k w) x = 0 ↔ lin (kr k) x = 0 ∧ lin u x = 0) := by
  obtain ⟨α,hα,hw⟩ := q.shift
  have hK : lin (kr k) x = 0 ∨ 2 ≤ lin (kr k) x ∨ lin (kr k) x ≤ -2 := by
    obtain ⟨j, hj, hj'⟩ := h.int_level x
    norm_num at hj'
    rw [hj]
    exact_mod_cast (show j = 0 ∨ 2 ≤ j ∨ j ≤ -2 by omega)
  simp only [center,lin_add,lin_smul,hw,lin_sub,pairSign,level,Int.cast_zero]
  exact scalar_align hK (pair_vals q.pair x) hα q.lower q.upper hr hr'

lemma Projection.center_norm (q : Projection k v u w b t) :
    dot (center k w) (center k w) ≤ N k + 0.5 := by
  rw [center,dot_add_self,dot_kr,dot_smul_right,q.orth,dot_smul_left,dot_smul_right]
  linarith only [q.norm.2]

lemma Projection.center_signed (q : Projection k v u w b t) (h : Base k 0 d) (y : Fin n → ℝ) :
    signed k (center k w) y =
      signed k (kr k) y + E k 0 (fun x => pairSign u x * lin y x) := by
  unfold signed E
  rw [← add_div,← Ex_add]
  congr 1
  refine Ex_congr fun x => ?_
  rw [(q.align h (by norm_num : (0:ℝ) < 0.8) (by norm_num) x).2.1]; ring

lemma Projection.center_mass (q : Projection k v u w b t) (h : Base k 0 d) (y : Fin n → ℝ) :
    massAbs k (center k w) y = E k 0 (fun x => pairZero u x * |lin y x|) := by
  unfold massAbs E
  congr 1
  refine Ex_congr fun x => ?_
  simp only [(q.align h (by norm_num : (0:ℝ) < 0.8) (by norm_num) x).2.2]
  simp only [pairZero,level,Int.cast_zero]
  by_cases hx : lin (kr k) x = 0 <;> by_cases hy : lin u x = 0 <;> simp [hx,hy]

lemma Projection.center_moment (q : Projection k v u w b t) (h : Base k 0 d) :
    moment k (center k w) = moment k (kr k) + 0.5 * signed k (kr k) w +
      E k 0 (fun _ => 1) - E k 0 (pairZero u) := by
  have h1 : moment k (center k w) = signed k (center k w) (center k w) := by
    simp only [moment,signed,sign_mul_abs']
  have h2 : signed k (kr k) (center k w) = moment k (kr k) + 0.5 * signed k (kr k) w := by
    unfold signed moment
    rw [← mul_div_assoc,← add_div,← Ex_mul_left,← Ex_add]
    congr 1
    refine Ex_congr fun x => ?_
    rw [center,lin_add,lin_smul,mul_add,sign_mul_abs']; ring
  rw [h1, q.center_signed h,h2,add_sub_assoc,← E_sub]
  congr 1
  obtain ⟨α,_,hw⟩ := q.shift
  unfold E
  congr 1
  refine Ex_congr fun x => ?_
  simp only [level,Int.cast_zero]
  split_ifs with hx
  · rw [center,lin_add,lin_smul,hw,lin_sub,lin_smul,hx,pairSign,pairZero]
    rcases pair_vals q.pair x with hy | hy | hy <;> norm_num [hy]
  · simp

end
end Halfspace.Z
