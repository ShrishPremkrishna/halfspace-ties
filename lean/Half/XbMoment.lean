import Half.XInterface
import Half.TieTools
import Half.Dist

/-! # Finite normalized slices and their moments -/

namespace Halfspace.X
open Real Finset MeasureTheory
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {R : ℝ}

def level (k : Fin n → ℤ) (j : ℤ) (x : Cube n) : ℝ := if lin (kr k) x = j then 1 else 0
def E (k : Fin n → ℤ) (j : ℤ) (f : Cube n → ℝ) : ℝ := Ex (fun x => f x * level k j x) / P k

lemma zpos (hn : 0 < N k) : 0 < z k := by unfold z; positivity
lemma Ppos (hn : 0 < N k) : 0 < P k := mul_pos k0_pos (zpos hn)

section
variable (k : Fin n → ℤ) (j : ℤ) (f g : Cube n → ℝ) (r : ℝ)

lemma E_add : E k j (fun x => f x + g x) = E k j f + E k j g := by
  simp only [E, add_mul, Ex_add, add_div]

lemma E_sub : E k j (fun x => f x - g x) = E k j f - E k j g := by
  simp only [E, sub_mul, Ex_sub, sub_div]

lemma E_mul : E k j (fun x => r * f x) = r * E k j f := by
  simp only [E, mul_assoc, Ex_mul_left, mul_div_assoc]

lemma E_sum {ι : Type*} (s : Finset ι) (F : ι → Cube n → ℝ) :
    E k j (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, E k j (F i) := by
  simp only [E, sum_mul, Ex_sum, sum_div]

lemma level_nn (x : Cube n) : 0 ≤ level k j x := by unfold level; split <;> norm_num
end

variable {j : ℤ} {f g : Cube n → ℝ}

lemma E_mono (hn : 0 < N k) (h : ∀ x, f x ≤ g x) : E k j f ≤ E k j g :=
  div_le_div_of_nonneg_right (Ex_mono fun x => mul_le_mul_of_nonneg_right (h x) (level_nn k j x)) (Ppos hn).le

lemma E_abs (hn : 0 < N k) (f : Cube n → ℝ) : |E k j f| ≤ E k j fun x => |f x| := by
  rw [E, abs_div, abs_of_pos (Ppos hn)]
  refine div_le_div_of_nonneg_right ((abs_Ex_le _).trans (le_of_eq (Ex_congr fun x => ?_))) (Ppos hn).le
  rw [abs_mul, abs_of_nonneg (level_nn k j x)]

/-- The same integral estimate gives the mass and the tilted mass. -/
lemma E_integral (hn : 0 < N k) (hR : 0 ≤ R) (ht : theta k ≤ R ^ 2)
    (j : ℤ) (f : Cube n → ℝ) {c A b : ℝ} (hc : 0 < c) (ha : 0 ≤ A) (hb : 0 ≤ b)
    (hc' : 1 ≤ 2 * c * b ^ 2)
    (hf : ∀ u : ℝ, Ex (fun x => f x * cos ((lin (kr k) x - j) * u)) ≤ A * exp (-c * D (kr k) u ^ 2)) :
    E k j f ≤ A * b * R := by
  have hk : k ≠ 0 := by rintro rfl; simp [N, kr] at hn
  have h4 := (div_le_iff₀ hn).mp ht
  have hp := holder_period k hk hc
  change (∫ u in (0)..π, exp (-c * D (kr k) u ^ 2)) ≤ √(π * (∑ i, kr k i ^ 4) / c) / N k at hp
  have hroot : √(π * (∑ i, kr k i ^ 4) / c) / N k ≤ π * P k * b * R := by
    have hh : P k ^ 2 = 2 / π / N k := by
      rw [P, mul_pow, k0_sq, z, div_pow, one_pow, sq_sqrt hn.le]; ring
    have hP := Ppos hn
    rw [div_le_iff₀ hn, sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ π * (R ^ 2 * N k) / c := by gcongr
      _ ≤ π * (R ^ 2 * N k) / c * (2 * c * b ^ 2) := le_mul_of_one_le_right (by positivity) hc'
      _ = _ := by simp only [mul_pow, hh]; field_simp
  have he : Ex (fun x => f x * level k j x)
      = (1 / π) * ∫ u in (0)..π, Ex fun x => f x * cos ((lin (kr k) x - j) * u) := by
    rw [integral_Ex _ fun x => by fun_prop, ← Ex_mul_left]
    refine Ex_congr fun x => ?_
    rw [intervalIntegral.integral_const_mul, level]; unfold kr; rw [ind_eq_int k j]; ring
  have hi : (∫ u in (0)..π, Ex fun x => f x * cos ((lin (kr k) x - j) * u))
      ≤ A * (π * P k * b * R) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hp.trans hroot) ha)
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on pi_pos.le (Continuous.intervalIntegrable (by unfold Ex; fun_prop) _ _)
      (((exp_D_cont (kr k) c).const_mul A).intervalIntegrable _ _) fun u _ => hf u
  rw [E, he, div_le_iff₀ (Ppos hn)]
  exact (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 1 / π)).trans (le_of_eq (by field_simp))

lemma E_one (hn : 0 < N k) (hR : 0 ≤ R) (ht : theta k ≤ R ^ 2) (j : ℤ) :
    E k j (fun _ => 1) ≤ R := by
  refine (E_integral hn hR ht j _ (c := 1/2) (A := 1) (b := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_).trans (by simp)
  intro u
  simp only [one_mul]
  have h := slF_eq (kr k) 0 0 j u
  simp only [slF, lin_zero, add_zero, zero_add, Pi.zero_apply] at h
  rw [h, show -(1 / 2 : ℝ) * D (kr k) u ^ 2 = -(D (kr k) u) ^ 2 / 2 by ring]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)).trans
    (by rw [one_mul]; exact abs_prod_cos_le _ _)

lemma E_exp (hn : 0 < N k) (hR : 0 ≤ R) (ht : theta k ≤ R ^ 2) (j : ℤ)
    (v : Fin n → ℝ) (hv : dot v v ≤ 1) : E k j (fun x => exp (lin v x)) ≤ 7.5 * R := by
  refine (E_integral hn hR ht j _ (c := 2 / π ^ 2) (A := exp (3 / 2)) (b := π/2)
    (by positivity) (by positivity) (by positivity) (by field_simp; norm_num)
    (moment_int v (kr k) hv j)).trans (mul_le_mul_of_nonneg_right ?_ hR)
  have he : exp (3 / 2) ≤ 4.5 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [← exp_natCast_mul, show (↑(2 : ℕ) : ℝ) * (3 / 2) = ↑(3 : ℕ) * 1 by norm_num, exp_natCast_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 3).trans (by norm_num)
  nlinarith [pi_lt_d2, pi_pos]

lemma cosh_term (y : ℝ) (m : ℕ) : y ^ (2 * m) / ↑(2 * m).factorial ≤ cosh y := by
  rw [cosh_eq_tsum]
  exact (hasSum_cosh y).summable.le_tsum m (fun i _ => by rw [pow_mul]; positivity)

lemma E_moments (hn : 0 < N k) (hR : 0 ≤ R) (ht : theta k ≤ R ^ 2) (j : ℤ)
    (v : Fin n → ℝ) (hv : dot v v ≤ 1) :
    E k j (fun x => lin v x ^ 2) ≤ 15 * R ∧ E k j (fun x => lin v x ^ 4) ≤ 180 * R := by
  have h := add_le_add (E_exp hn hR ht j v hv) (E_exp hn hR ht j (-v) (by simpa [dot] using hv))
  have e : ∀ x, lin (-v) x = -lin v x := fun x => by simp [lin]
  rw [← E_add] at h
  simp only [e] at h
  constructor
  · refine (E_mono hn fun x => ?_).trans (h.trans (by linarith))
    have ht' := cosh_term (lin v x) 1
    norm_num [Nat.factorial, Real.cosh_eq] at ht'
    linarith
  · refine (E_mono hn fun x => ?_).trans ((E_mul k j _ 12).le.trans
      ((mul_le_mul_of_nonneg_left h (by norm_num)).trans (by linarith)))
    have ht' := cosh_term (lin v x) 2
    norm_num [Nat.factorial, Real.cosh_eq] at ht'
    linarith

end
end Halfspace.X
