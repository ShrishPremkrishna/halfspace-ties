import Half.Resonance
import Half.Finish

/-! # Halfspaces with small coefficients -/

namespace Halfspace

open Real Filter Finset Topology

/-- In the even case the integer form has ties, so `w = 0` is impossible. -/
theorem ne_zero_of_no_ties {n : ℕ → ℕ} (L : Lat n) (hp : L.p = 0) (w : ∀ m, Fin (n m) → ℝ)
    (ht : ∀ m x, lin (L.kr m + w m) x ≠ 0) : ∀ᶠ m in atTop, w m ≠ 0 := by
  have h := L.slice (fun _ => 0) (fun m => by simp) (by simp) (fun _ => 0) (fun m => by simp [hp]) (by simp)
    (fun _ => 0) 0 (fun m => by simp) (fun _ => 1) (Or.inr (Or.inl rfl)) (k0 / 2) (half_pos k0_pos)
  filter_upwards [h] with m hm hw
  have : Ex (fun x : Cube (n m) => (1 : ℝ) * (if lin (L.kr m) x = ((0 : ℤ) : ℝ) then 1 else 0)) ≠ 0 := fun h0 => by
    rw [h0, Ex_const, mul_zero, mul_one, zero_sub, abs_neg, abs_of_pos k0_pos] at hm
    linarith [k0_pos]
  obtain ⟨x, hx⟩ := exists_of_Ex_ne_zero this
  refine ht m x ?_
  rw [hw, add_zero]
  by_contra hc
  exact hx (by simp [hc])

theorem resonant {n : ℕ → ℕ} (L : Lat n) (w : ∀ m, Fin (n m) → ℝ) (S : ℝ) (hS : ∀ m, dot (w m) (w m) ≤ S)
    (hw : ∀ m i, |w m i| ≤ 1 / 2) (ho : ∀ m, dot (w m) (L.kr m + w m) = 0) (ht : ∀ m x, lin (L.kr m + w m) x ≠ 0) :
    ∃ c > 0, ∃ᶠ m in atTop, k0 ^ 2 * (1 + c / L.N m) ≤ W (L.kr m + w m) := by
  obtain ⟨η1, p1, h1⟩ := finish_one L.B
  obtain ⟨η2, p2, h2⟩ := finish_two L.B ⌈8 * S + 8⌉₊
  obtain ⟨η3, p3, h3⟩ := finish_odd L.B
  set η := min 1 (min η1 (min η2 η3))
  have p0 : 0 < η := by positivity
  have q0 : η ≤ 1 := min_le_left _ _
  have q1 : η ≤ η1 := (min_le_right _ _).trans (min_le_left _ _)
  have q2 : η ≤ η2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have q3 : η ≤ η3 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨c, c0, hc⟩ := trichotomy η p0
  have hall : ∀ᶠ m in atTop, c ≤ Delta L.p (w m) ∨ CaseI η L.p (w m) ∨ CaseII η L.p (w m) := by
    by_cases hp : L.p = 0
    · filter_upwards [ne_zero_of_no_ties L hp w ht] with m hm using hc _ _ _ (hw m) fun _ => hm
    · exact Eventually.of_forall fun m => hc _ _ _ (hw m) fun h => absurd h hp
  rcases frequently_or_distrib.1 hall.frequently with h | h
  · refine ⟨c / 2, half_pos c0, (h.and_eventually ((L.excess w S hS ho (c / 2) (half_pos c0)).and
      (L.one_le_b4.and (L.eventually_N_ge 1)))).mono ?_⟩
    rintro m ⟨h4, h5, h6, h7⟩
    exact drop_b4 h6 (lt_of_lt_of_le one_pos h7) (by linarith) h5
  rcases frequently_or_distrib.1 h with h | h
  · have hp : L.p = 0 := (h.exists).elim fun m hm => hm.1
    rw [hp] at h
    exact ⟨1 / 16, by norm_num, h1 η ⟨p0, q1⟩ n L le_rfl hp w ht h⟩
  have h' : ∃ᶠ m in atTop, (∃ (A : Finset (Fin (n m))) (v : Fin (n m) → ℝ), IsHalf A v ∧ Even A.card ∧ 4 ≤ A.card ∧
      A.card ≤ ⌈8 * S + 8⌉₊ ∧ dot (w m - v) (w m - v) ≤ η ^ 2) ∨
      (L.p = 1 ∧ ∃ (A : Finset (Fin (n m))) (v : Fin (n m) → ℝ), IsHalf A v ∧ A.card = 2 ∧ dot (w m - v) (w m - v) ≤ η ^ 2) := by
    refine h.mono ?_
    rintro m ⟨A, v, hv, hA, hA2, hA4, hr⟩
    by_cases h4 : 4 ≤ #A
    · refine Or.inl ⟨A, v, hv, hA, h4, ?_, hr⟩
      have e : v = w m - (w m - v) := by abel
      have h5 := dot_self_nonneg (w m + (w m - v))
      have h6 : dot v v = dot (w m) (w m) - 2 * dot (w m) (w m - v) + dot (w m - v) (w m - v) := by
        conv_lhs => rw [e]
        exact dot_sub_self _ _
      rw [dot_add_self] at h5
      rw [hv.dot_self] at h6
      have h7 : (#A : ℝ) ≤ 8 * S + 8 := by nlinarith [hS m]
      exact_mod_cast h7.trans (Nat.le_ceil _)
    · have h2 : #A = 2 := by obtain ⟨r, hr⟩ := hA; omega
      refine Or.inr ⟨?_, A, v, hv, h2, hr⟩
      have : L.p ≠ 0 := fun h0 => h4 (hA4 h0)
      omega
  rcases frequently_or_distrib.1 h' with h | h
  · exact ⟨1 / 50, by norm_num, h2 η ⟨p0, q2⟩ n L le_rfl w ht h⟩
  · exact ⟨1 / 32, by norm_num, h3 η ⟨p0, q3⟩ n L le_rfl (h.exists.elim fun m hm => hm.1) w ht (h.mono fun m hm => hm.2)⟩

theorem W_ge_abs {n : ℕ} (a : Fin n → ℝ) (h : ∑ i, a i ^ 2 = 1) : (Ex fun x => |lin a x|) ^ 2 ≤ W a := by
  have := W_ge a (r := 1) (fun _ => a) fun p q hpq => absurd (Subsingleton.elim p q) hpq
  simp only [univ_unique, sum_singleton, dot_self_eq, h, div_one] at this
  refine le_trans (le_of_eq ?_) this
  congr 2; funext x
  rcases lt_trichotomy (lin a x) 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · simp [h]
  · rw [Real.sign_of_pos h, abs_of_pos h]; ring

theorem regular_halfspaces : ∃ δ > 0, ∃ c > 0, ∀ (n : ℕ) (a : Fin n → ℝ), ∑ i, a i ^ 2 = 1 →
    (∀ i, |a i| ≤ δ) → (∀ x, lin a x ≠ 0) → 2 / π + c * ∑ i, a i ^ 4 ≤ W a := by
  by_contra hcon
  push Not at hcon
  have pos : ∀ m : ℕ, (0 : ℝ) < 1 / ((m : ℝ) + 1) := fun m => by positivity
  choose n a h1 hd ht hW using fun m : ℕ => hcon (1 / ((m : ℝ) + 1)) (pos m) (1 / ((m : ℝ) + 1)) (pos m)
  have lim : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hβ : ∀ m, 0 ≤ ∑ i, a m i ^ 4 := fun m => sum_nonneg fun i _ => by positivity
  rcases dichotomy n a h1 (fun ε hε => (lim.eventually_le_const hε).mono fun m hm i => (hd m i).trans hm) with h | h
  · obtain ⟨m, h2, h3⟩ := ((h (1 / 24) (by norm_num)).and (lim.eventually_le_const (show (0 : ℝ) < k0 ^ 2 / 12 by have := k0_pos; positivity))).exists
    have h4 := W_ge_abs (a m) (h1 m)
    have h5 := pow_le_pow_left₀ (mul_nonneg k0_pos.le (by linarith [hβ m])) h2 2
    have h6 := hW m
    rw [← k0_sq] at h6
    nlinarith [mul_le_mul_of_nonneg_right h3 (hβ m), sq_nonneg (k0 * ∑ i, a m i ^ 4)]
  · obtain ⟨φ, hφ, L, w, ρ, S, C, hL⟩ := h
    have ht' : ∀ m x, lin (L.kr m + w m) x ≠ 0 := fun m x h0 => ht (φ m) x (by rw [(hL m).2.2.2.2.1, lin_smul, h0, mul_zero])
    obtain ⟨c, c0, hc⟩ := resonant L w S (fun m => (hL m).2.1) (fun m => (hL m).2.2.1) (fun m => (hL m).2.2.2.1) ht'
    have hk := k0_pos
    have lim' := (lim.comp hφ.tendsto_atTop).mul_const (|C| + 1)
    rw [zero_mul] at lim'
    obtain ⟨m, h2, h3, h4⟩ := (hc.and_eventually ((lim'.eventually_lt_const (show 0 < k0 ^ 2 * c by positivity)).and (L.eventually_N_ge 1))).exists
    obtain ⟨hρ, -, -, -, e, hC⟩ := hL m
    have h6 := hW (φ m)
    conv_lhs at h6 => rw [e, W_smul _ hρ]
    rw [← k0_sq] at h6
    have h7 := h2.trans h6.le
    have N0 : 0 < L.N m := lt_of_lt_of_le one_pos h4
    have h8 : k0 ^ 2 * (c / L.N m) ≤ 1 / ((φ m : ℝ) + 1) * ∑ i, a (φ m) i ^ 4 := by linarith
    have h9 : k0 ^ 2 * c ≤ 1 / ((φ m : ℝ) + 1) * ((∑ i, a (φ m) i ^ 4) * L.N m) := by
      calc _ = k0 ^ 2 * (c / L.N m) * L.N m := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right h8 N0.le
        _ = _ := by ring
    have h10 := h9.trans (mul_le_mul_of_nonneg_left (hC.trans ((le_abs_self C).trans (by linarith : |C| ≤ |C| + 1))) (pos _).le)
    exact absurd (lt_of_le_of_lt h10 h3) (lt_irrefl _)

end Halfspace
