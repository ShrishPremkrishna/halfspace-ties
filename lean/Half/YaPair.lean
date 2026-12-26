import Half.YbScalar
import Half.Threshold

/-! # Two-coordinate tests for the first moment and the Fourier weight -/

namespace Halfspace.Y
open Real Finset
variable {n : ℕ} {u v : Fin n → ℝ}

lemma oriented_pair (v : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    ∃ u, IsPair u ∧ dot v u = |v i| + |v j| ∧ v j = |v j| * u j ∧
      ∀ x : Cube n, (if lin u (fl j x) = 0 then (1 : ℝ) else 0) =
        1 - if lin u x = 0 then 1 else 0 := by
  have orient (x : ℝ) : ∃ s, (s = 1 ∨ s = -1) ∧ x * s = |x| ∧ x = |x| * s := by
    rcases le_total 0 x with h | h
    · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h]; ring, by rw [abs_of_nonneg h]; ring⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos h]; ring, by rw [abs_of_nonpos h]; ring⟩
  obtain ⟨s, hs, hs1, -⟩ := orient (v i)
  obtain ⟨t, ht, ht1, ht2⟩ := orient (v j)
  let u : Fin n → ℝ := fun l => (if l = i then s else 0) + (if l = j then t else 0)
  refine ⟨u, ⟨i, j, s, t, hij, hs, ht, rfl⟩, ?_, ?_, ?_⟩
  · unfold u; rw [dot_pair, hs1, ht1]
  · simpa [u, hij.symm] using ht2
  intro x
  have lu (x : Cube n) : lin u x = s * sg (x i) + t * sg (x j) := by
    simp [u, lin, add_mul, sum_add_distrib]
  rw [lu, lu, sg_fl, sg_fl, ite_eq_right hij, ite_eq_left rfl]
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> cases x i <;> cases x j <;> norm_num [sg]

lemma sign_dot (hu : IsPair u) (w : Fin n → ℝ) :
    Ex (fun x => Real.sign (lin u x) * lin w x) = dot u w / 2 := by
  have h (x : Cube n) : Real.sign (lin u x) * lin w x = lin u x * lin w x / 2 := by
    rw [sign_pair (pair_vals hu x)]; ring
  rw [Ex_congr h, Ex_div, Ex_lin_mul]

lemma pair_moment (v : Fin n → ℝ) (hv : dot v v = 1) {i j : Fin n} (hij : i ≠ j) :
    (|v i| + |v j|) / 2 + √(1 - 2 * |v i| * |v j|) / (2 * √2) ≤ Ex (fun x => |lin v x|) := by
  obtain ⟨u, hu, hq, hj, hf⟩ := oriented_pair v hij
  set w := v - |v j| • u
  have hw : dot w w = 1 - 2 * |v i| * |v j| := by
    unfold w
    rw [dot_sub_self, dot_smul_right, dot_smul_left, dot_smul_right, hu.dot_self, hq, hv]
    ring
  have hwj : w j = 0 := by simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← hj, sub_self]
  have hh : Ex (fun x => |lin w x| * (if lin u x = 0 then 1 else 0)) =
      Ex (fun x => |lin w x| * (1 - if lin u x = 0 then 1 else 0)) := by
    rw [← Ex_equiv (fl j)]
    refine Ex_congr fun x => ?_
    rw [lin_fl, hwj, hf]; simp
  simp only [mul_sub, mul_one, Ex_sub] at hh
  have hpt (x : Cube n) : Real.sign (lin u x) * lin v x +
      |lin w x| * (if lin u x = 0 then 1 else 0) ≤ |lin v x| := by
    by_cases hx : lin u x = 0
    · simp [w, lin_sub, lin_smul, hx]
    rw [ite_eq_right hx, mul_zero, add_zero]
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_sign_le _))
  have h := Ex_mono hpt
  rw [Ex_add, sign_dot hu, dot_comm u v, hq] at h
  have hs := szarek w
  rw [hw] at hs
  rw [show ∀ a : ℝ, a / (2 * √2) = a / √2 / 2 from fun a => by rw [div_div, mul_comm]]
  linarith

lemma pair_weight (hv : dot v v = 1) (hf : ∀ x, lin v x ≠ 0)
    (hu : IsPair u) (hq : 1 ≤ dot v u) : 0.75 ^ 2 ≤ W v := by
  set α := dot v u / 2
  set b := v - α • u
  have ho : dot b u = 0 := by rw [show b = v - α • u from rfl, dot_sub_left, dot_smul_left, hu.dot_self]; unfold α; ring
  have hb : dot b b = 1 - 2 * α ^ 2 := by
    unfold b
    rw [dot_sub_self, dot_smul_right, dot_smul_left, dot_smul_right, hv, hu.dot_self]
    unfold α; ring
  have hn : b ≠ 0 := by
    intro he
    have heq := sub_eq_zero.mp (show v - α • u = 0 from he)
    have h1 (x : Cube n) : |lin u x| = 2 := by
      have h2 := hf x
      rw [heq, lin_smul] at h2
      rcases pair_vals hu x with hx | hx | hx
      · simp [hx] at h2
      · norm_num [hx]
      · norm_num [hx]
    have h3 := sign_dot hu u
    norm_num [sign_mul_abs', h1, hu.dot_self] at h3
  set τ := √(dot b b)
  set w := hat b
  have ht : 0 < τ := hat_pos hn
  have hw : dot w w = 1 := hat_self hn
  have hwu : dot w u = 0 := by unfold w; rw [hat_dot, ho, mul_zero]
  have hτ : τ ^ 2 = 1 - 2 * α ^ 2 := (sq_sqrt (dot_self_nonneg _)).trans hb
  have hα : 1 / 2 ≤ α := by unfold α; linarith
  have htrial : (1 / 2 : ℝ) * τ ≤ α * (1 / √2) := by
    apply le_of_sq_le_sq _ (mul_nonneg (by linarith) (by positivity))
    rw [mul_pow, mul_pow, div_pow (1 : ℝ) (√2), sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith
  let c := (1 / 2 : ℝ) • u + (1 / √2 : ℝ) • w
  have hc : dot c c = 1 := by
    unfold c
    rw [dot_add_self, dot_smul_left, dot_smul_right, dot_smul_left, dot_smul_right,
      dot_smul_left, dot_smul_right, dot_comm u w, hwu, hw, hu.dot_self]
    field_simp; nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hpt (x : Cube n) :
      1 / 2 * |lin u x| + 1 / √2 * (Real.sign (lin u x) * lin w x +
        |lin w x| * (if lin u x = 0 then 1 else 0)) ≤ Real.sign (lin v x) * lin c x := by
    have he : lin v x = α * lin u x + τ * lin w x := by
      have h1 : lin b x = τ * lin w x := lin_hat b x
      rw [← h1, show b = v - α • u from rfl, lin_sub, lin_smul]
      ring
    unfold c; rw [he, lin_add, lin_smul, lin_smul]
    exact pair_point (by positivity) ht htrial _ _ (he ▸ hf x)
  have hh := Ex_mono hpt
  rw [Ex_add, Ex_mul_left, Ex_mul_left, Ex_add, sign_dot hu, dot_comm u w, hwu] at hh
  have h1 : Ex (fun x => |lin u x|) = 1 := by
    have h2 := sign_dot hu u
    simpa only [sign_mul_abs', hu.dot_self, div_self (two_ne_zero (α := ℝ))] using h2
  have h2 := mul_le_mul_of_nonneg_left (pair_lower u hu w hw hwu) (by positivity : (0 : ℝ) ≤ 1 / √2)
  rw [show (1 / √2 : ℝ) * (1 / (2 * √2)) = 1 / 4 by field_simp; nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]] at h2
  have h3 : 0.75 ≤ Ex (fun x => Real.sign (lin v x) * lin c x) := by rw [h1] at hh; linarith
  have h4 := W_ge v (r := 1) (fun _ => c) fun i j hij => absurd (Subsingleton.elim i j) hij
  simp only [univ_unique, sum_singleton, hc, div_one] at h4
  exact (pow_le_pow_left₀ (by norm_num) h3 2).trans h4

end Halfspace.Y
