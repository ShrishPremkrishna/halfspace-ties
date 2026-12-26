import Half.YaAffine
import Half.RPeel

/-! # Comparing degree-one projections, and discarding a small remainder -/

namespace Halfspace.R
open Real Finset
noncomputable section
variable {n m : ℕ}

def coef (f : Cube n → ℝ) (i : Fin n) := Ex fun x => f x * sg (x i)
def mass (f : Cube n → ℝ) := dot (coef f) (coef f)
def ties (a : Fin n → ℝ) := Ex fun x => if lin a x = 0 then 1 else (0 : ℝ)

lemma mass_eq (f : Cube n → ℝ) :
    mass f = ∑ i, (Ex fun x => f x * sg (x i)) ^ 2 := dot_self_eq _

lemma jensen (f : Cube n → ℝ) : (Ex f) ^ 2 ≤ Ex fun x => f x ^ 2 := by
  simpa using Ex_cs f (fun _ => 1)

lemma sq_bound {x b : ℝ} (h : |x| ≤ b) : x ^ 2 ≤ b ^ 2 := by
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) h 2

lemma mass_le {f : Cube n → ℝ} (hf : ∀ x, |f x| ≤ 1) : mass f ≤ 1 := by
  have h := Ex_cs f (lin (coef f))
  rw [Ex_sq, Ex_mul_lin] at h
  change mass f ^ 2 ≤ _ * mass f at h
  have h1 : Ex (fun x => f x ^ 2) ≤ 1 := by
    rw [← Ex_const (n := n) 1]
    exact Ex_mono fun x => by simpa using sq_bound (hf x)
  nlinarith [show 0 ≤ mass f from dot_self_nonneg _]

lemma mass_compare (f g : Cube n → ℝ) (hf : ∀ x, |f x| ≤ 1) {e : ℝ} (he : 0 ≤ e)
    (hd : Ex (fun x => (f x - g x) ^ 2) ≤ e ^ 2) : mass f ≤ mass g + 2 * e := by
  have h := Ex_cs (fun x => f x - g x) (lin (coef f))
  simp only [sub_mul, Ex_sub, Ex_mul_lin, Ex_sq] at h
  have h1 := h.trans (mul_le_mul hd (mass_le hf) (dot_self_nonneg _) (sq_nonneg _))
  rw [mul_one] at h1
  have h2 := (le_abs_self _).trans (abs_le_of_sq_le_sq h1 he)
  have h3 := dot_self_nonneg (coef f - coef g)
  rw [dot_sub_self] at h3
  change mass f - dot (coef f) (coef g) ≤ e at h2
  unfold mass at *
  linarith

def avg (f : Cube n → Cube m → ℝ) (x : Cube n) := Ex (f x)
def vec (f : Cube n → Cube m → ℝ) (j : Fin m) := Ex fun x => coef (f x) j

lemma split_weight (f : Cube n → Cube m → ℝ) :
    Y.blockWeight f = mass (avg f) + dot (vec f) (vec f) := by
  rw [Y.blockWeight, mass_eq, dot_self_eq]
  simp only [Ex_mul_right, avg, vec, coef]

lemma diff_point (H L r σ : ℝ) (hr : 1 ≤ r) (hs : 0 < σ) :
    (Real.sign H - Real.sign (H + L)) ^ 2 ≤
      4 * (if |H + L| ≤ 4 * r * σ then 1 else (0:ℝ)) + 4 * (L ^ 2 / (r * σ) ^ 2) := by
  have h4 : (Real.sign H - Real.sign (H + L)) ^ 2 ≤ 4 := by
    have h := sq_bound ((abs_sub (Real.sign H) (Real.sign (H + L))).trans
      (add_le_add (abs_sign_le _) (abs_sign_le _)))
    norm_num at h
    exact h
  have hr0 : 0 < r := by linarith
  split_ifs with h
  · linarith [show 0 ≤ L ^ 2 / (r * σ) ^ 2 by positivity]
  by_cases hl : r * σ ≤ |L|
  · have h1 : 1 ≤ L ^ 2 / (r * σ) ^ 2 := by
      rw [le_div_iff₀ (by positivity), one_mul, ← sq_abs L]
      exact pow_le_pow_left₀ (by positivity) hl _
    linarith
  have he : Real.sign H = Real.sign (H + L) := by
    rcases lt_or_ge (H + L) 0 with h' | h'
    · rw [abs_of_neg h'] at h
      rw [Real.sign_of_neg (by linarith [neg_le_abs L] : H < 0), Real.sign_of_neg h']
    · rw [abs_of_nonneg h'] at h
      rw [Real.sign_of_pos (by linarith [le_abs_self L] : 0 < H),
        Real.sign_of_pos (by linarith [abs_nonneg L] : 0 < H + L)]
  rw [he, sub_self]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  positivity

lemma drop_weight (h : Fin n → ℝ) (v : Fin m → ℝ) (r σ : ℝ) (hr : 1 ≤ r) (hs : 0 < σ)
    (hv : dot v v = σ ^ 2) (hf : ∀ x y, lin h x + lin v y ≠ 0)
    (hp : r ^ 2 * Ex (fun x => Ex fun y =>
      if |lin h x + lin v y| ≤ 4 * r * σ then 1 else (0:ℝ)) ≤ 1) :
    W h + ties h ^ 2 ≤ Y.blockWeight (fun x y => Real.sign (lin h x + lin v y)) + 14 / r := by
  let f := fun x y => Real.sign (lin h x + lin v y)
  let g := fun x => Real.sign (lin h x)
  have hr0 : 0 < r := by linarith
  have hd : Ex (fun x => Ex fun y => (g x - f x y) ^ 2) ≤ 8 / r ^ 2 := by
    have h1 := Ex_mono fun x => Ex_mono fun y => diff_point (lin h x) (lin v y) r σ hr hs
    simp only [Ex_add, Ex_mul_left, Ex_div, Ex_sq, hv, Ex_const] at h1
    refine h1.trans ?_
    rw [show σ ^ 2 / (r * σ) ^ 2 = 1 / r ^ 2 by field_simp]
    field_simp
    linarith
  have hc := mass_compare g (avg f) (fun x => abs_sign_le _) (show 0 ≤ 3 / r by positivity)
    ((Ex_mono fun x => show (g x - avg f x) ^ 2 ≤ Ex (fun y => (g x - f x y) ^ 2) by
      simpa only [Ex_sub, Ex_const, avg] using jensen (fun y => g x - f x y)).trans
      (hd.trans (by rw [div_pow]; gcongr; norm_num)))
  have ht : ties h ^ 2 ≤ 8 / r ^ 2 := by
    refine (jensen _).trans (le_trans (Ex_mono fun x => ?_) hd)
    rw [← Ex_const (n := m) ((if lin h x = 0 then 1 else (0:ℝ)) ^ 2)]
    refine Ex_mono fun y => ?_
    split_ifs with hx
    · have hz : g x = 0 := by simp [g, hx]
      rw [hz]
      unfold f
      rcases lt_or_gt_of_ne (hf x y) with hy | hy
      · norm_num [Real.sign_of_neg hy]
      · norm_num [Real.sign_of_pos hy]
    · simpa using sq_nonneg (g x - f x y)
  rw [split_weight]
  have hW : W h = mass g := (mass_eq g).symm
  rw [hW]
  have h8 : 8 / r ^ 2 ≤ 8 / r := by gcongr; nlinarith
  change mass g + _ ≤ mass (avg f) + dot (vec f) (vec f) + _
  linarith [dot_self_nonneg (vec f), show 14 / r = 2 * (3 / r) + 8 / r by ring]

end
end Halfspace.R
