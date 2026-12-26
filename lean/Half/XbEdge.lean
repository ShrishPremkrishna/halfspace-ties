import Half.XbRange
import Half.XbStein
import Half.Tail

/-! # Endpoint averages and oriented differences on the discrete cube -/

namespace Halfspace.X
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {p : Fin 2} {d : ℝ}

def coeff (k : Fin n → ℤ) := z k • kr k
def Y (k : Fin n → ℤ) := lin (coeff k)
def av (i : Fin n) (B : Cube n → ℝ) (x : Cube n) : ℝ := (B x + B (fl i x)) / 2
def df (i : Fin n) (B : Cube n → ℝ) (x : Cube n) : ℝ := sg (x i) * (B x - B (fl i x)) / 2
def cross (k : Fin n → ℤ) (i : Fin n) (x : Cube n) : ℝ :=
  sg (x i) * ((if 0 ≤ Y k x then 1 else 0) - (if 0 ≤ Y k (fl i x) then 1 else 0))
def Jump (k : Fin n → ℤ) (B : Cube n → ℝ) : ℝ :=
  (∑ i, coeff k i * Ex (fun x => cross k i x * B x)) / k0

lemma coeff_nn (h : Profile k p d) (i : Fin n) : 0 ≤ coeff k i :=
  mul_nonneg (zpos h.pos).le (kr_nonneg h.nn i)

lemma coeff_sq (hn : 0 < N k) : ∑ i, coeff k i ^ 2 = 1 := by
  simp only [coeff, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum, z_sq hn]
  exact div_mul_cancel₀ _ hn.ne'

lemma coeff_cube (h : Profile k p d) : ∑ i, coeff k i ^ 3 ≤ z k * √(theta k) := by
  have hh := sum_cube_le _ (coeff_sq h.pos)
  simp only [abs_of_nonneg (coeff_nn h _), ← pow_succ] at hh
  refine hh.trans (le_of_eq ?_)
  have he : ∑ i, coeff k i ^ 4 = z k ^ 2 * theta k := by
    simp only [coeff, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
    rw [show z k ^ 4 = z k ^ 2 * z k ^ 2 by ring, mul_assoc]
    congr 1
    rw [z_sq h.pos, theta]; ring
  rw [he, sqrt_mul (sq_nonneg _), sqrt_sq (zpos h.pos).le]

lemma refl_fl (i : Fin n) (x : Cube n) : fl i (fl i x) = x := (fl i).left_inv x

lemma Ex_av (i : Fin n) (B : Cube n → ℝ) : Ex (av i B) = Ex B := by
  unfold av; rw [Ex_div, Ex_add, Ex_equiv]; ring

lemma Ex_df (i : Fin n) (B : Cube n → ℝ) : Ex (df i B) = Ex (fun x => B x * sg (x i)) := by
  have h := Ex_equiv (fl i) (fun x => B x * sg (x i))
  simp only [sg_fl, ite_true, mul_neg, Ex_neg] at h
  have he (x : Cube n) : df i B x = (B x * sg (x i) - B (fl i x) * sg (x i))/2 := by unfold df; ring
  rw [Ex_congr he, Ex_div, Ex_sub]
  linarith

lemma Ex_by_parts (v : Fin n → ℝ) (B : Cube n → ℝ) :
    ∑ i, v i * Ex (df i B) = Ex (fun x => B x * lin v x) := by
  rw [Ex_mul_lin]; simp only [dot, Ex_df]

lemma cross_av (i : Fin n) (B : Cube n → ℝ) :
    Ex (fun x => cross k i x * av i B x) = Ex (fun x => cross k i x * B x) := by
  rw [← Ex_av i (fun x => cross k i x * B x)]
  refine Ex_congr fun x => ?_
  simp only [av, cross, refl_fl, sg_fl, ite_true]
  ring

lemma diff_lin (v : Fin n → ℝ) (i : Fin n) (x : Cube n) :
    lin v x - lin v (fl i x) = 2 * (v i * sg (x i)) := by rw [lin_fl]; ring

lemma edge_F (h : Profile k p d) (i : Fin n) (x : Cube n) :
    |df i (fun y => F (Y k y)) x - cross k i x / 2 -
      coeff k i * av i (fun y => J (Y k y)) x| ≤ 2 * coeff k i ^ 2 := by
  have he : Y k x - Y k (fl i x) = 2 * (coeff k i * sg (x i)) := diff_lin _ _ _
  have hc := coeff_nn h i
  unfold df cross av
  cases hi : x i
  · rw [hi, show sg false = -1 by rfl] at he
    have e : Y k (fl i x) - Y k x = 2 * coeff k i := by linarith
    have hh := stein_edge hc e
    have hj : (if Y k x < 0 ∧ 0 ≤ Y k (fl i x) then (1:ℝ) else 0) =
        (if 0 ≤ Y k (fl i x) then 1 else 0) - (if 0 ≤ Y k x then 1 else 0) := by split_ifs <;> grind
    rw [hj] at hh
    rw [show sg false = -1 by rfl]
    convert hh using 2; ring
  · rw [hi, show sg true = 1 by rfl, mul_one] at he
    have hh := stein_edge hc he
    have hj : (if Y k (fl i x) < 0 ∧ 0 ≤ Y k x then (1:ℝ) else 0) =
        (if 0 ≤ Y k x then 1 else 0) - (if 0 ≤ Y k (fl i x) then 1 else 0) := by split_ifs <;> grind
    rw [hj] at hh
    rw [show sg true = 1 by rfl, one_mul, one_mul]
    exact hh

end
end Halfspace.X
