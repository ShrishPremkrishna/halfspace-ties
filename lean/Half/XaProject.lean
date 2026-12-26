import Half.XaTie
import Half.XaPeak

/-! # Projections near a signed pair or a vector of halves -/

namespace Halfspace.X
open Finset Real
variable {n : ℕ} {k : Fin n → ℤ} {p : Fin 2} {d : ℝ} {A : Finset (Fin n)}
  {u U a r : Fin n → ℝ} {t : ℝ}

lemma narrow_large (h : Narrow k p d) : 10 ^ 16 ≤ N k := by
  have ht := pow_le_pow_left₀ (zpos h.pos).le h.tiny 2
  rw [z_sq h.pos, div_le_iff₀ h.pos] at ht
  linarith

lemma pair_angle (h : Narrow k 0 d) (hu : IsPair u) :
    4 * dot (kr k) u ^ 2 ≤ dot (kr k) (kr k) := by
  have he (i) : |kr k i| ≤ 1 / 4 * √(N k) := by
    rw [abs_of_nonneg (kr_nonneg h.nn i)]
    have hi := h.bound i
    rw [z, div_mul_eq_mul_div, one_mul, div_le_iff₀ (sqrt_pos.mpr h.pos)] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right (by linarith [h.max]) (sqrt_nonneg _))
  have hh := pow_le_pow_left₀ (abs_nonneg _) (hu.abs_dot_le he) 2
  rw [sq_abs, mul_pow, mul_pow, sq_sqrt h.pos.le] at hh
  change 4 * dot (kr k) u ^ 2 ≤ dot (kr k) (kr k)
  rw [dot_self_eq]
  change _ ≤ N k
  linarith

/-- Keep both projected coefficients. This avoids dividing by the coefficient of k. -/
lemma project_pair (k u r : Fin n → ℝ) (hu : dot u u = 2) (hN : 3 ≤ dot k k)
    (hk : 4 * dot k u ^ 2 ≤ dot k k) (ht : 0 < t)
    (hr : dot r r ≤ (0.15 * t) ^ 2) :
    ∃ (α γ : ℝ) (b : Fin n → ℝ), k + t • u + r = ((1 + α) • k + (t + γ) • u) + b ∧
      dot b k = 0 ∧ dot b u = 0 ∧ |α| ≤ 0.15 * t ∧ |γ| ≤ 0.30 * t ∧ √(dot b b) ≤ 0.16 * t := by
  set N := dot k k with hNd
  set κ := dot k u with hκ
  set A := dot r k with hA
  set R := dot r u with hR
  set q := 0.15 * t with hq
  have q0 : 0 < q := by positivity
  have hA2 : A ^ 2 ≤ q ^ 2 * N := (dot_cs r k).trans (mul_le_mul_of_nonneg_right hr (by linarith))
  have hR2 : R ^ 2 ≤ 2 * q ^ 2 := by have := dot_cs r u; rw [hu] at this; linarith
  set E := 2 * N - κ ^ 2 with hE
  have E0 : 7 / 4 * N ≤ E := by linarith
  have Ep : 0 < E := by linarith
  set α := (2 * A - κ * R) / E with hα
  set γ := (N * R - κ * A) / E with hγ
  have a1 : α ^ 2 ≤ q ^ 2 := by
    rw [hα, div_pow, div_le_iff₀ (by positivity)]
    have h1 : (2 * A - κ * R) ^ 2 ≤ 2 * (4 * A ^ 2 + κ ^ 2 * R ^ 2) := by nlinarith [sq_nonneg (2 * A + κ * R)]
    have h2 : κ ^ 2 * R ^ 2 ≤ (N / 4) * (2 * q ^ 2) := mul_le_mul (by linarith) hR2 (sq_nonneg _) (by linarith)
    have h3 : (7 / 4 * N) ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (by linarith) E0 2
    have h4 : 9 * N ≤ (7 / 4 * N) ^ 2 := by nlinarith
    calc _ ≤ q ^ 2 * (9 * N) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (h4.trans h3) (sq_nonneg _)
  have g1 : γ ^ 2 ≤ (2 * q) ^ 2 := by
    rw [hγ, div_pow, div_le_iff₀ (by positivity)]
    have h1 : (N * R - κ * A) ^ 2 ≤ 2 * (N ^ 2 * R ^ 2 + κ ^ 2 * A ^ 2) := by nlinarith [sq_nonneg (N * R + κ * A)]
    have h2 : κ ^ 2 * A ^ 2 ≤ (N / 4) * (q ^ 2 * N) := mul_le_mul (by linarith) hA2 (sq_nonneg _) (by linarith)
    have h5 : N ^ 2 * R ^ 2 ≤ N ^ 2 * (2 * q ^ 2) := mul_le_mul_of_nonneg_left hR2 (sq_nonneg _)
    have h3 : (7 / 4 * N) ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (by linarith) E0 2
    calc _ ≤ (2 * q) ^ 2 * (9 / 8 * N ^ 2) := by linarith
      _ ≤ (2 * q) ^ 2 * E ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  set b := r - α • k - γ • u with hb
  have b1 : dot b k = 0 := by
    rw [hb, dot_sub_left, dot_sub_left, dot_smul_left, dot_smul_left, dot_comm u k, ← hA, ← hκ, ← hNd, hα, hγ]
    field_simp; rw [hE]; ring
  have b2 : dot b u = 0 := by
    rw [hb, dot_sub_left, dot_sub_left, dot_smul_left, dot_smul_left, hu, ← hR, ← hκ, hα, hγ]
    field_simp; rw [hE]; ring
  have b3 : dot b b ≤ q ^ 2 := by
    have e : r = b + (α • k + γ • u) := by rw [hb]; abel
    have h0 : dot b (α • k + γ • u) = 0 := by rw [dot_add_right, dot_smul_right, dot_smul_right, b1, b2]; ring
    have : dot r r = dot b b + dot (α • k + γ • u) (α • k + γ • u) := by
      conv_lhs => rw [e]
      rw [dot_add_self, h0]; ring
    linarith [dot_self_nonneg (α • k + γ • u)]
  refine ⟨α, γ, b, ?_, b1, b2, abs_le_of_sq_le_sq a1 q0.le, ?_, ?_⟩
  · rw [hb]; module
  · exact (abs_le_of_sq_le_sq g1 (by positivity)).trans (by rw [hq]; linarith)
  · exact ((sqrt_le_left q0.le).mpr b3).trans (by rw [hq]; linarith)

lemma pair_aligned (h : Narrow k 0 d) (hu : IsPair u) (ht : 0 < t) (ht' : t ≤ 1 / 2)
    {α γ : ℝ} (ha : |α| ≤ 0.15 * t) (hg : |γ| ≤ 0.30 * t) (x : Cube n) :
    Aligned (lin (kr k + (1 / 2 : ℝ) • u) x)
      (lin ((1 + α) • kr k + (t + γ) • u) x) t := by
  have he : lin (kr k) x = 0 ∨ 2 ≤ lin (kr k) x ∨ lin (kr k) x ≤ -2 := by
    obtain ⟨j, hj, hj'⟩ := lin_int' k x
    rw [h.par] at hj'
    norm_num at hj'
    unfold kr
    rw [hj]
    exact_mod_cast (show j = 0 ∨ 2 ≤ j ∨ j ≤ -2 by omega)
  have h1 : 0.42 ≤ 1 + α - t := by linarith [(abs_le.mp ha).1]
  have h2 : 0 ≤ t / 2 + γ := by linarith [(abs_le.mp hg).1]
  have h3 : t / 2 + γ ≤ 0.4 := by linarith [(abs_le.mp hg).2]
  simp only [lin_add, lin_smul]
  set m := lin (kr k) x
  set y := lin u x
  have hy : -2 ≤ y ∧ y ≤ 2 := by rcases pair_vals hu x with e | e | e <;> constructor <;> linarith
  have h4 := mul_le_mul_of_nonneg_left hy.1 h2
  have h5 := mul_le_mul_of_nonneg_left hy.2 h2
  rcases he with e | e | e
  · rw [e]
    unfold Aligned
    rcases pair_vals hu x with ey | ey | ey <;> change y = _ at ey <;> rw [ey] <;>
      refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;> linarith
  · have h6 := mul_le_mul h1 e (by norm_num) (by linarith)
    exact ⟨by intro; linarith [hy.1], by intro; linarith, by intro; linarith [hy.1]⟩
  · have h6 := mul_le_mul_of_nonneg_left e (show 0 ≤ 1 + α - t by linarith)
    exact ⟨by intro; linarith [hy.2], by intro; linarith [hy.2], by intro; linarith⟩

lemma pair_support (hu : IsPair u) : ∃ A, IsHalf A ((1 / 2 : ℝ) • u) ∧ A.card = 2 := by
  obtain ⟨i, j, s, s', hij, hs, hs', rfl⟩ := hu
  refine ⟨{i, j}, ⟨?_, ?_⟩, by simp [hij]⟩
  · intro l hl
    simp only [mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl <;> rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;>
      norm_num [hij, Ne.symm hij]
  · intro l hl
    simp at hl
    simp [hl.1, hl.2]

lemma pair_gain (input : TieInput n) (h : Narrow k 0 d) (he : Estimates k 0 d)
    (hu : IsPair u) (ht : 0 < t) (ht' : t ≤ 1 / 2)
    (hr : dot r r ≤ (0.15 * t) ^ 2) (hf : ∀ x, lin (kr k + t • u + r) x ≠ 0) :
    0.005 ≤ N k * (W (kr k + t • u + r) / k0 ^ 2 - 1) := by
  have hN : 3 ≤ dot (kr k) (kr k) := by
    rw [dot_self_eq]
    change 3 ≤ N k
    linarith [narrow_large h]
  obtain ⟨α, γ, b, heq, hbk, hbu, ha, hg, hb⟩ :=
    project_pair _ _ _ hu.dot_self hN (pair_angle h hu) ht hr
  obtain ⟨S, hS, hc⟩ := pair_support hu
  apply tie_gain input h he hS (by rw [hc]; decide) hc.ge (by omega) (fun _ => rfl)
    hf heq hb _ _ (pair_aligned h hu ht ht' ha hg)
  · rw [dot_add_right, dot_smul_right, hbk, hbu]; ring
  · intro; rw [dot_smul_right, hbu, mul_zero]

lemma halves_gain (input : TieInput n) (h : Narrow k p d) (he : Estimates k p d)
    (hu : IsHalf A U) (ha : Even A.card) (h₂ : 2 < A.card) (h₄ : A.card ≤ 44)
    (hr : dot r r ≤ 0.074 ^ 2) (hf : ∀ x, lin (kr k + U + r) x ≠ 0) :
    0.005 ≤ N k * (W (kr k + U + r) / k0 ^ 2 - 1) := by
  set C := kr k + U
  have hN : 1 ≤ dot C C := by
    have h1 := dot_self_nonneg (C + U)
    have he : C - U = kr k := add_sub_cancel_right _ _
    have h2 : dot (C - U) (C - U) = N k := by rw [he, dot_self_eq]; rfl
    rw [dot_sub_self] at h2
    rw [dot_add_self] at h1
    have h3 : (A.card : ℝ) ≤ 44 := by exact_mod_cast h₄
    linarith [half_dot hu, narrow_large h]
  obtain ⟨l, b, hl, hscale, hbo, hb⟩ := decomp_two C r hN (by norm_num) (by norm_num) hr
  have hf' (x) : lin (C + b) x ≠ 0 := by
    have hh := hf x
    rw [hscale, lin_smul] at hh
    exact right_ne_zero_of_mul hh
  rw [hscale, W_smul _ hl]
  exact tie_gain input h he hu ha h₂.le h₄ (by omega) hf' rfl (t := 1)
    ((sqrt_le_left (by norm_num)).mpr (by linarith)) hbo (by omega)
    (fun x => ⟨fun hh => hh, fun _ => by rw [one_mul], fun _ => by rw [one_mul]⟩)

end Halfspace.X
