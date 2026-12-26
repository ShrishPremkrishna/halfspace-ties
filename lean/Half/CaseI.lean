import Half.Excess
import Half.Szarek
import Half.Normal
import Half.TieTools
import Half.TieAlg

/-! # Breaking the ties of a pair -/

namespace Halfspace

open Real Filter Topology Finset

/-! ### The values of a pair -/

lemma pair_support {n : ℕ} {u : Fin n → ℝ} (hu : IsPair u) : ∃ A : Finset (Fin n), A.card ≤ 2 ∧ ∀ i ∉ A, u i = 0 := by
  obtain ⟨i, j, s, s', -, -, -, rfl⟩ := hu
  refine ⟨{i, j}, card_le_two, fun l hl => ?_⟩
  simp only [mem_insert, mem_singleton, not_or] at hl
  simp [hl.1, hl.2]

lemma pair_vals {n : ℕ} {u : Fin n → ℝ} (hu : IsPair u) (x : Cube n) : lin u x = 0 ∨ lin u x = 2 ∨ lin u x = -2 := by
  obtain ⟨i, j, s, s', -, hs, hs', rfl⟩ := hu
  have : lin (fun l => (if l = i then s else 0) + (if l = j then s' else 0)) x = s * sg (x i) + s' * sg (x j) := by
    simp [lin, add_mul, sum_add_distrib]
  rw [this]
  have h1 : sg (x i) = 1 ∨ sg (x i) = -1 := by cases x i <;> simp [sg]
  have h2 : sg (x j) = 1 ∨ sg (x j) = -1 := by cases x j <;> simp [sg]
  rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> norm_num

lemma sign_pair {U : ℝ} (hU : U = 0 ∨ U = 2 ∨ U = -2) : Real.sign U = U / 2 := by
  rcases hU with h | h | h <;> rw [h]
  · simp
  · rw [Real.sign_of_pos (by norm_num)]; norm_num
  · rw [Real.sign_of_neg (by norm_num)]; norm_num

/-- `K` even, `|t U| ≤ 6/5`: the size of `K + t U`. -/
lemma pair_big {l : ℤ} (hl : l % 2 = 0) (h0 : l ≠ 0) {t U : ℝ} (ht : 0 < t) (ht' : t ≤ 3 / 5) (hU : U = 0 ∨ U = 2 ∨ U = -2) :
    2 / 5 * |(l : ℝ)| ≤ |(l : ℝ) + t * U| ∧ 2 ≤ |(l : ℝ)| := by
  have h1 : (2 : ℝ) ≤ |(l : ℝ)| := by
    have : 2 ≤ |l| := by
      rcases lt_or_gt_of_ne h0 with h | h
      · rw [abs_of_neg h]; omega
      · rw [abs_of_pos h]; omega
    exact_mod_cast this
  have h2 : |t * U| ≤ 6 / 5 := by
    rw [abs_mul, abs_of_pos ht]
    rcases hU with h | h | h <;> rw [h] <;> norm_num <;> linarith
  have h3 := abs_sub_abs_le_abs_sub (l : ℝ) (-(t * U))
  rw [abs_neg, sub_neg_eq_add] at h3
  exact ⟨by linarith, h1⟩

lemma sign_shift {l : ℤ} (hl : l % 2 = 0) {t U : ℝ} (ht : 0 < t) (ht' : t ≤ 3 / 5) (hU : U = 0 ∨ U = 2 ∨ U = -2) :
    Real.sign ((l : ℝ) + t * U) = Real.sign (l : ℝ) + (if (l : ℝ) = 0 then 1 else 0) * (U / 2) := by
  have h2 : |t * U| ≤ 6 / 5 := by
    rw [abs_mul, abs_of_pos ht]
    rcases hU with h | h | h <;> rw [h] <;> norm_num <;> linarith
  have h2' := abs_le.1 h2
  by_cases h0 : l = 0
  · subst h0
    simp only [Int.cast_zero, zero_add, ite_true, one_mul, Real.sign_zero]
    rcases hU with h | h | h <;> rw [h]
    · simp
    · rw [Real.sign_of_pos (by linarith)]; norm_num
    · rw [Real.sign_of_neg (by linarith)]; norm_num
  · have h0' : (l : ℝ) ≠ 0 := by exact_mod_cast h0
    rw [ite_eq_right h0', zero_mul, add_zero]
    rcases lt_or_gt_of_ne h0 with h | h
    · have : (l : ℝ) ≤ -2 := by exact_mod_cast (by omega : l ≤ -2)
      rw [Real.sign_of_neg (by linarith), Real.sign_of_neg (by linarith)]
    · have : (2 : ℝ) ≤ l := by exact_mod_cast (by omega : 2 ≤ l)
      rw [Real.sign_of_pos (by linarith), Real.sign_of_pos (by linarith)]

/-- Where the sign changes: the bounds for `|B|` and for `t (1 + |K|)`. -/
lemma flip_loss_one {l : ℤ} (hl : l % 2 = 0) {t U B y β η : ℝ} (ht : 0 < t) (ht' : t ≤ 3 / 5) (hU : U = 0 ∨ U = 2 ∨ U = -2)
    (hB : B = β * y) (hβ : 0 ≤ β) (hη : 0 < η) (hη' : η ≤ 1) (hβ' : β ≤ η * t) (h : |(l : ℝ) + t * U| ≤ |B| ∧ (l : ℝ) + t * U ≠ 0) :
    |B| ≤ η * t * (50 * (exp |y| / (1 + (l : ℝ) ^ 2))) ∧ t * (1 + |(l : ℝ)|) ≤ η * t * (200 * (exp |y| / (1 + (l : ℝ) ^ 2))) := by
  obtain ⟨h1, h2⟩ := h
  have hy := abs_nonneg y
  have hBy : |B| ≤ η * t * |y| := by rw [hB, abs_mul, abs_of_nonneg hβ]; gcongr
  have y2 := sq_le_two_exp y
  have y3 := cube_le_six_exp y
  have hηt : 0 < η * t := by positivity
  by_cases h0 : l = 0
  · subst h0
    simp only [Int.cast_zero, zero_add, abs_zero, add_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_one] at h1 h2 ⊢
    have h3 : 2 * t ≤ |B| := by
      refine le_trans (le_of_eq ?_) h1
      rw [abs_mul, abs_of_pos ht]
      rcases hU with h | h | h
      · exact absurd (by rw [h, mul_zero]) h2
      · rw [h]; norm_num; ring
      · rw [h]; norm_num; ring
    have h4 : 2 ≤ η * |y| := by
      refine le_of_mul_le_mul_right (a := t) ?_ ht
      calc 2 * t ≤ η * t * |y| := h3.trans hBy
        _ = _ := by ring
    have h5 : |y| ≤ |y| ^ 2 := by nlinarith
    constructor
    · refine hBy.trans ?_
      gcongr; linarith [exp_pos |y|]
    · have h6 : (1 : ℝ) ≤ η * |y| ^ 2 := by nlinarith
      calc t = t * 1 := (mul_one _).symm
        _ ≤ t * (η * |y| ^ 2) := by gcongr
        _ ≤ t * (η * (2 * exp |y|)) := by gcongr
        _ ≤ _ := by have : 0 < η * t * exp |y| := by positivity
                    nlinarith
  · obtain ⟨h3, h4⟩ := pair_big hl h0 ht ht' hU
    set K := |(l : ℝ)| with hK
    have e : (l : ℝ) ^ 2 = K ^ 2 := (sq_abs _).symm
    rw [e]
    have h5 : K ≤ 5 / 2 * |B| := by linarith
    have hB0 := abs_nonneg B
    have h6 : 1 + K ^ 2 ≤ 8 * |B| ^ 2 := by nlinarith
    have hηt1 : η * t ≤ 3 / 5 := by nlinarith
    have h7 : |B| ^ 3 ≤ η * t * (9 / 25 * (6 * exp |y|)) := by
      calc _ ≤ (η * t * |y|) ^ 3 := by gcongr
        _ = η * t * ((η * t) ^ 2 * |y| ^ 3) := by ring
        _ ≤ η * t * ((3 / 5) ^ 2 * (6 * exp |y|)) := by gcongr
        _ = _ := by norm_num
    have hE := exp_pos |y|
    have hp : 0 < η * t * exp |y| := by positivity
    have h8 : |B| * (1 + K ^ 2) ≤ η * t * exp |y| * 18 := by
      calc _ ≤ |B| * (8 * |B| ^ 2) := by gcongr
        _ = 8 * |B| ^ 3 := by ring
        _ ≤ _ := by linarith
    have hd : 0 < 1 + K ^ 2 := by positivity
    constructor
    · rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ hd]; linarith
    · rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ hd]
      have h9 : t * (1 + K) ≤ 9 / 4 * |B| := by nlinarith
      calc _ ≤ 9 / 4 * |B| * (1 + K ^ 2) := by gcongr
        _ ≤ _ := by linarith

variable {n : ℕ → ℕ}

/-- The mean of the third direction in the case I. -/
lemma one_third (L : Lat n) (hp : L.p = 0) (u b : ∀ m, Fin (n m) → ℝ) (t : ℕ → ℝ)
    (h : ∀ m, IsPair (u m) ∧ 0 < t m ∧ t m ≤ 3 / 5 ∧ dot (b m) (L.kr m) = 0 ∧ dot (b m) (u m) = 0 ∧ ∀ x, lin (L.kr m + t m • u m + b m) x ≠ 0) :
    ∀ δ > 0, ∀ᶠ m in atTop, b m ≠ 0 ∧
    k0 * (1 / (2 * √2)) - 3 * δ ≤ √(L.N m) * Ex fun x => Real.sign (lin (L.kr m + t m • u m + b m) x) * lin (hat (b m)) x := by
  intro δ hδ
  choose A hA hA0 using fun m => pair_support (h m).1
  have hbk : ∀ m, dot (hat (b m)) (L.kr m) = 0 := fun m => by rw [hat_dot, (h m).2.2.2.1, mul_zero]
  have hbu : ∀ m, dot (hat (b m)) (u m) = 0 := fun m => by rw [hat_dot, (h m).2.2.2.2.1, mul_zero]
  have ho : Tendsto (fun m => dot (hat (b m)) (L.kr m) / √(L.N m)) atTop (𝓝 0) := by simp only [hbk, zero_div]; exact tendsto_const_nhds
  have hdep : ∀ m (φ : ℝ → ℝ), DepOn (A m) fun x => φ (lin (u m) x) := fun m φ x x' hx => by
    simp only; rw [lin_dep (hA0 m) hx]
  have g1 := good_abs L (fun m => hat (b m)) (fun m => hat_self_le _) ho hA
  have g2 := good_id L (fun m => hat (b m)) (fun m => hat_self_le _) ho hA
  have g0 := good_one L hA
  have F1 : ∀ (m : ℕ) (_ : ℤ) (x : Cube (n m)), |if lin (u m) x = 0 then (1 : ℝ) else 0| ≤ 1 := fun m j x => by split_ifs <;> simp
  have F2 : ∀ (m : ℕ) (_ : ℤ) (x : Cube (n m)), |lin (u m) x / 2| ≤ 1 := fun m j x => by
    rcases pair_vals (h m).1 x with h | h | h <;> rw [h] <;> norm_num
  have e1 := slice_dep L hA g1 0 1 (fun m _ x => if lin (u m) x = 0 then 1 else 0) F1 (fun m _ => hdep m fun r => if r = 0 then 1 else 0) δ hδ
  have e0 := slice_dep L hA g0 0 1 (fun m _ x => if lin (u m) x = 0 then 1 else 0) F1 (fun m _ => hdep m fun r => if r = 0 then 1 else 0)
    (k0 / 4) (by have := k0_pos; positivity)
  have e2 := slice_dep L hA g2 0 1 (fun m _ x => lin (u m) x / 2) F2 (fun m _ => hdep m fun r => r / 2) δ hδ
  have e3 := L.sign_lin (fun m => hat (b m)) (fun m => hat_self_le _) ho δ hδ
  filter_upwards [e0, e1, e2, e3, L.N_pos] with m a0 a1 a2 a3 hN
  have hs := sqrt_pos.2 hN
  obtain ⟨hu, ht, ht', -, -, hne⟩ := h m
  have hKint : ∀ x, ∃ l : ℤ, lin (L.kr m) x = l ∧ l % 2 = 0 := fun x => by
    obtain ⟨l, hl, hl2⟩ := lin_int' (L.k m) x
    refine ⟨l, hl, ?_⟩
    rw [hl2, L.par m, hp]; rfl
  simp only [CharP.cast_eq_zero, neg_zero, Icc_self, sum_singleton, hp, Fin.coe_ofNat_eq_mod, Nat.zero_mod, filter_singleton, EuclideanDomain.zero_mod,
    ite_true, Int.cast_zero, one_mul] at a0 a1 a2
  have hzero : ∀ x, (if lin (L.kr m + t m • u m) x = 0 then (1 : ℝ) else 0) = (if lin (u m) x = 0 then 1 else 0) * (if lin (L.kr m) x = 0 then 1 else 0) := fun x => by
    obtain ⟨l, hl, hl2⟩ := hKint x
    rw [lin_add, lin_smul, hl]
    have hU := pair_vals hu x
    by_cases h0 : l = 0
    · subst h0
      simp only [Int.cast_zero, zero_add, mul_eq_zero, ht.ne', false_or, ite_true, mul_one]
    · have h1 := pair_big hl2 h0 ht ht' hU
      have h2 : (l : ℝ) + t m * lin (u m) x ≠ 0 := by
        intro h3; rw [h3, abs_zero] at h1; linarith [h1.1, h1.2]
      have h3 : (l : ℝ) ≠ 0 := by exact_mod_cast h0
      simp only [h2, h3, ite_false, mul_zero]
  have hsgn : ∀ x, Real.sign (lin (L.kr m + t m • u m) x) = Real.sign (lin (L.kr m) x) + lin (u m) x / 2 * (if lin (L.kr m) x = 0 then 1 else 0) := fun x => by
    obtain ⟨l, hl, hl2⟩ := hKint x
    rw [lin_add, lin_smul, hl, sign_shift hl2 ht ht' (pair_vals hu x)]; ring
  simp only [← hzero] at a0 a1
  -- `b` is not zero
  have hhalf : 1 / 2 ≤ Ex fun x => if lin (u m) x = 0 then (1 : ℝ) else 0 := by
    have h1 : ∀ x, 1 - lin (u m) x * lin (u m) x / 4 = if lin (u m) x = 0 then (1 : ℝ) else 0 := fun x => by
      rcases pair_vals hu x with h | h | h <;> rw [h] <;> norm_num
    rw [← Ex_congr h1, Ex_sub, Ex_const, Ex_div, Ex_lin_mul, hu.dot_self]; norm_num
  have hb : b m ≠ 0 := by
    intro hb
    have h1 := (abs_le.1 a0).1
    have h2 : Ex (fun x => if lin (L.kr m + t m • u m) x = 0 then (1 : ℝ) else 0) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at h1; nlinarith [k0_pos]
    obtain ⟨x, hx⟩ := exists_of_Ex_ne_zero h2
    have h3 : lin (L.kr m + t m • u m) x = 0 := by by_contra h; exact hx (ite_eq_right h)
    have h4 := hne x
    rw [hb, add_zero] at h4; exact h4 h3
  refine ⟨hb, ?_⟩
  have hcond := pair_lower (u m) hu (hat (b m)) (hat_self hb) (hbu m)
  have hpt : ∀ x, lin (hat (b m)) x * (lin (u m) x / 2 * (if lin (L.kr m) x = 0 then 1 else 0)) + Real.sign (lin (L.kr m) x) * lin (hat (b m)) x
      + |lin (hat (b m)) x| * (if lin (L.kr m + t m • u m) x = 0 then 1 else 0)
      ≤ Real.sign (lin (L.kr m + t m • u m + b m) x) * lin (hat (b m)) x := fun x => by
    have h1 := tie_hat (L.kr m + t m • u m) hb x (hne x)
    rw [hsgn] at h1
    linarith
  have h5 := mul_le_mul_of_nonneg_left (Ex_mono hpt) hs.le
  rw [Ex_add, Ex_add, mul_add, mul_add] at h5
  have e4 : Ex (fun x => lin (hat (b m)) x * (lin (u m) x / 2)) = 0 := by
    have : ∀ x, lin (hat (b m)) x * (lin (u m) x / 2) = lin (hat (b m)) x * lin (u m) x / 2 := fun x => by ring
    rw [Ex_congr this, Ex_div, Ex_lin_mul, hbu m, zero_div]
  rw [e4] at a2
  rw [hbk m] at a3
  have h6 := mul_le_mul_of_nonneg_left hcond k0_pos.le
  have b1 := (abs_le.1 a1).1
  have b2 := (abs_le.1 a2).1
  have b3 := (abs_le.1 a3).1
  linarith

/-- The vector `w0 = λ l - k` for `l = k + t u`. -/
lemma w0_facts {n : ℕ} (k u : Fin n → ℝ) {t N : ℝ} (hu : dot u u = 2) (hN : dot k k = N) (hN1 : 100 ≤ N) (ht : 0 < t) (ht' : t ≤ 3 / 5)
    (hk : |dot k u| ≤ 1 / 10 * √N) :
    let l := k + t • u
    let c := dot k l / dot l l
    N / 4 ≤ dot l l ∧ 0 < c ∧ c ≤ 2 ∧ |c - 1| ≤ t ∧ t ^ 2 ≤ dot (c • l - k) (c • l - k) := by
  intro l c
  have hs : √N ^ 2 = N := sq_sqrt (by linarith)
  have hs1 : 10 ≤ √N := by rw [le_sqrt (by norm_num) (by linarith)]; linarith
  set κ := dot k u with hκ
  have e1 : dot l l = N + 2 * t * κ + 2 * t ^ 2 := by
    simp only [l]; rw [dot_add_self, dot_smul_right, dot_smul_left, dot_smul_right, hu, hN]; ring
  have e2 : dot k l = N + t * κ := by simp only [l]; rw [dot_add_right, dot_smul_right, hN]
  have h1 := abs_le.1 hk
  have h2 : |t * κ| ≤ 3 / 50 * √N := by
    rw [abs_mul, abs_of_pos ht]
    calc _ ≤ 3 / 5 * (1 / 10 * √N) := by gcongr
      _ = _ := by ring
  have h2' := abs_le.1 h2
  have h3 : √N ≤ N / 10 := by nlinarith
  have hl : 9 / 10 * N ≤ dot l l := by rw [e1]; nlinarith [sq_nonneg t]
  have hl0 : 0 < dot l l := by linarith
  have e3 : c - 1 = -(t * κ + 2 * t ^ 2) / dot l l := by
    simp only [c]; rw [e2, div_sub_one hl0.ne', e1]; ring
  have h4 : |κ + 2 * t| ≤ 1 / 4 * √N := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by positivity : 0 < 2 * t)]; linarith
  have h5 : |c - 1| ≤ t := by
    rw [e3, abs_div, abs_of_pos hl0, div_le_iff₀ hl0, abs_neg, show t * κ + 2 * t ^ 2 = t * (κ + 2 * t) by ring, abs_mul, abs_of_pos ht]
    gcongr; linarith
  have h5' := abs_le.1 h5
  refine ⟨by linarith, by linarith, by linarith, h5, ?_⟩
  have h6 := (proj_facts k l).2.2 hl0.ne'
  have e4 : l - k = t • u := by simp only [l]; rw [add_sub_cancel_left]
  have e5 : dot (t • u) l = t * (κ + 2 * t) := by simp only [l]; rw [dot_smul_left, dot_add_right, dot_smul_right, hu, dot_comm u k]; ring
  change dot (c • l - k) (c • l - k) = _ at h6
  rw [h6, e4, e5, dot_smul_left, dot_smul_right, hu]
  have h7 : (t * (κ + 2 * t)) ^ 2 / dot l l ≤ t ^ 2 := by
    rw [div_le_iff₀ hl0, mul_pow]
    gcongr
    have := pow_le_pow_left₀ (abs_nonneg _) h4 2
    rw [sq_abs, mul_pow, hs] at this
    linarith
  linarith

lemma abs_sign_le (r : ℝ) : |Real.sign r| ≤ 1 := by rcases Real.sign_apply_eq r with h | h | h <;> rw [h] <;> norm_num

lemma sign_mul_self' (r : ℝ) : Real.sign r * r = |r| := by
  rcases lt_trichotomy r 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · simp [h]
  · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]

lemma sign_same {L B : ℝ} (h : |B| < |L|) : Real.sign (L + B) = Real.sign L := by
  have h1 := abs_lt.1 h
  rcases lt_trichotomy L 0 with h2 | h2 | h2
  · rw [abs_of_neg h2] at h1; rw [Real.sign_of_neg h2, Real.sign_of_neg (by linarith)]
  · rw [h2, abs_zero] at h; exact absurd h (not_lt.2 (abs_nonneg _))
  · rw [abs_of_pos h2] at h1; rw [Real.sign_of_pos h2, Real.sign_of_pos (by linarith)]

/-- The two losses at one point. -/
lemma one_point {l : ℤ} (hl : l % 2 = 0) {t U B y β η c : ℝ} (ht : 0 < t) (ht' : t ≤ 3 / 5) (hU : U = 0 ∨ U = 2 ∨ U = -2)
    (hB : B = β * y) (hβ : 0 ≤ β) (hη : 0 < η) (hη' : η ≤ 1) (hβ' : β ≤ η * t) (hc0 : 0 < c) (hc : c ≤ 2) (hc1 : |c - 1| ≤ t) :
    |(l : ℝ) + t * U| - 100 * η * (exp |y| / (1 + (l : ℝ) ^ 2)) ≤ Real.sign ((l : ℝ) + t * U + B) * ((l : ℝ) + t * U) ∧
    Real.sign ((l : ℝ) + t * U) * (c * ((l : ℝ) + t * U) - l) - 1600 * η * t * (exp |y| / (1 + (l : ℝ) ^ 2))
      ≤ Real.sign ((l : ℝ) + t * U + B) * (c * ((l : ℝ) + t * U) - l) := by
  have hE : 0 < exp |y| / (1 + (l : ℝ) ^ 2) := by positivity
  have g1 := flip_ineq ((l : ℝ) + t * U) B
  by_cases hf : |(l : ℝ) + t * U| ≤ |B| ∧ (l : ℝ) + t * U ≠ 0
  · obtain ⟨a1, a2⟩ := flip_loss_one hl ht ht' hU hB hβ hη hη' hβ' hf
    set E := exp |y| / (1 + (l : ℝ) ^ 2)
    rw [ite_eq_left hf] at g1
    have h1 : η * t * E ≤ η * E := by
      have : t ≤ 1 := by linarith
      calc _ = η * E * t := by ring
        _ ≤ η * E * 1 := by gcongr
        _ = _ := mul_one _
    refine ⟨by linarith, ?_⟩
    have h2 : |c * ((l : ℝ) + t * U) - l| ≤ 4 * (t * (1 + |(l : ℝ)|)) := by
      have hU2 : |U| ≤ 2 := by rcases hU with h | h | h <;> rw [h] <;> norm_num
      rw [show c * ((l : ℝ) + t * U) - l = (c - 1) * l + c * t * U by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < c * t)]
      have b1 : |c - 1| * |(l : ℝ)| ≤ t * |(l : ℝ)| := by gcongr
      have b2 : c * t * |U| ≤ 2 * t * 2 := by gcongr
      nlinarith [mul_nonneg ht.le (abs_nonneg (l : ℝ))]
    have h3 : |(Real.sign ((l : ℝ) + t * U) - Real.sign ((l : ℝ) + t * U + B)) * (c * ((l : ℝ) + t * U) - l)| ≤ 2 * (4 * (t * (1 + |(l : ℝ)|))) := by
      rw [abs_mul]
      gcongr
      exact (abs_sub _ _).trans (by linarith [abs_sign_le ((l : ℝ) + t * U), abs_sign_le ((l : ℝ) + t * U + B)])
    have h4 := (le_abs_self _).trans h3
    rw [sub_mul] at h4
    linarith
  · rw [ite_eq_right hf, mul_zero, sub_zero] at g1
    have hp1 : 0 < 100 * η * (exp |y| / (1 + (l : ℝ) ^ 2)) := by positivity
    have hp2 : 0 < 1600 * η * t * (exp |y| / (1 + (l : ℝ) ^ 2)) := by positivity
    refine ⟨by linarith, ?_⟩
    by_cases h0 : (l : ℝ) + t * U = 0
    · have hl0 : l = 0 := by
        by_contra h
        obtain ⟨b1, b2⟩ := pair_big hl h ht ht' hU
        rw [h0, abs_zero] at b1; linarith
      rw [h0, hl0]; simp; positivity
    · have : |B| < |(l : ℝ) + t * U| := by by_contra h; exact hf ⟨not_lt.1 h, h0⟩
      rw [sign_same this]; linarith

lemma third_num {z N : ℝ} (hN : 0 < N) (h : k0 * (1 / (2 * √2)) - 3 * (k0 / 10000) ≤ √N * z) : k0 ^ 2 * (1 / 8 - 3 / 10000) / N ≤ z ^ 2 := by
  have hk := k0_pos
  have h22 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h2p : 0 < √2 := by positivity
  have h21 : (1 : ℝ) ≤ √2 := one_le_sqrt.2 (by norm_num)
  have h23 : √2 ≤ 2 := by nlinarith
  set r := 1 / (2 * √2) with hr
  have hr1 : r ≤ 1 / 2 := by rw [hr, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hr2 : r ^ 2 = 1 / 8 := by rw [hr, div_pow, mul_pow, h22]; norm_num
  have hr3 : 1 / 4 ≤ r := by rw [hr, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have t3 := sq_from_root hN (c := k0 * (r - 3 / 10000)) (mul_nonneg hk.le (by linarith)) (le_trans (le_of_eq (by ring)) h)
  have t5 : k0 ^ 2 * (1 / 8 - 3 / 10000) ≤ (k0 * (r - 3 / 10000)) ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  exact (div_le_div_of_nonneg_right t5 hN.le).trans t3

lemma one_combine {b4 S h T N η Cs X1 X2 X3 Y : ℝ} (hN : 0 < N)
    (h1 : k0 ^ 2 * (1 + (b4 / 6 + 1 / 3 - (S + 1 - 2 * h) - 1 / 10000) / N) ≤ Y) (t1 : Y - 4 * (100 * η * Cs) / N ≤ X1)
    (t2 : (k0 ^ 2 * T - 4 * (1600 * η * Cs)) / N ≤ X2) (t3 : k0 ^ 2 * (1 / 8 - 3 / 10000) / N ≤ X3)
    (t4 : -(1 / 50) - 4 * (1 / 10000) ≤ 2 * h - S - 1 / 2 + T) :
    k0 ^ 2 * (1 + ((b4 - 1) / 6 + 1 / 10 - (400 + 6400) * Cs / k0 ^ 2 * η) / N) ≤ X1 + X2 + X3 := by
  have hk2 : 0 < k0 ^ 2 := by have := k0_pos; positivity
  have hk0 : k0 ≠ 0 := k0_pos.ne'
  have e : k0 ^ 2 * (1 + (b4 / 6 + 1 / 3 - (S + 1 - 2 * h) - 1 / 10000) / N) - 4 * (100 * η * Cs) / N + (k0 ^ 2 * T - 4 * (1600 * η * Cs)) / N
      + k0 ^ 2 * (1 / 8 - 3 / 10000) / N
      = k0 ^ 2 * (1 + ((b4 / 6 + 1 / 3 - (S + 1 - 2 * h) - 1 / 10000) + T + (1 / 8 - 3 / 10000) - (400 + 6400) * Cs / k0 ^ 2 * η) / N) := by
    field_simp; ring
  have h5 : k0 ^ 2 * (1 + ((b4 - 1) / 6 + 1 / 10 - (400 + 6400) * Cs / k0 ^ 2 * η) / N)
      ≤ k0 ^ 2 * (1 + ((b4 / 6 + 1 / 3 - (S + 1 - 2 * h) - 1 / 10000) + T + (1 / 8 - 3 / 10000) - (400 + 6400) * Cs / k0 ^ 2 * η) / N) := by
    refine mul_le_mul_of_nonneg_left (add_le_add_right (div_le_div_of_nonneg_right ?_ hN.le) _) hk2.le
    linarith
  linarith

/-- The case I for one vector. -/
lemma one_final {n : ℕ} (k u b : Fin n → ℝ) {t η N Cs b4 c : ℝ} (hu : IsPair u) (ht : 0 < t) (ht' : t ≤ 3 / 5) (hbk : dot b k = 0) (hbu : dot b u = 0)
    (hbη : dot b b ≤ (η * t) ^ 2) (hη0 : 0 < η) (hη1 : η ≤ 1) (hCs : 0 < Cs) (hN : 0 < N)
    (hint : ∀ x, ∃ l : ℤ, lin k x = l ∧ l % 2 = 0) (hl : N / 4 ≤ dot (k + t • u) (k + t • u)) (hc0 : 0 < c) (hc2 : c ≤ 2) (hc1 : |c - 1| ≤ t)
    (hwl : dot (c • (k + t • u) - k) (k + t • u) = 0) (hσt : t ^ 2 ≤ dot (c • (k + t • u) - k) (c • (k + t • u) - k))
    (hσS : dot (c • (k + t • u) - k) (c • (k + t • u) - k) ≤ 18 / 25)
    (h1 : k0 ^ 2 * (1 + (b4 / 6 + 1 / 3 - Ex (fun x => sd 0 (lin (c • (k + t • u) - k) x) ^ 2) - 1 / 10000) / N)
      ≤ (Ex fun x => |lin (c • (k + t • u)) x|) ^ 2 / dot (c • (k + t • u)) (c • (k + t • u)))
    (h2 : k0 * (Ex (fun x => H 0 (lin (c • (k + t • u) - k) x)) - dot (c • (k + t • u) - k) (c • (k + t • u) - k)
        - 1 / 10000 * √(dot (c • (k + t • u) - k) (c • (k + t • u) - k)))
      ≤ √N * Ex fun x => Real.sign (lin (k + t • u) x) * lin (c • (k + t • u) - k) x)
    (h3 : √N * Ex (fun x => exp |lin (hat b) x| / (1 + lin k x ^ 2)) ≤ Cs) (hb : b ≠ 0)
    (h5 : k0 * (1 / (2 * √2)) - 3 * (k0 / 10000) ≤ √N * Ex fun x => Real.sign (lin (k + t • u + b) x) * lin (hat b) x) :
    k0 ^ 2 * (1 + ((b4 - 1) / 6 + 1 / 10 - (400 + 6400) * Cs / k0 ^ 2 * η) / N) ≤ W (k + t • u + b) := by
  have hk := k0_pos
  have hs := sqrt_pos.2 hN
  set l := k + t • u with hldef
  set w := c • l - k with hwdef
  set σ := √(dot w w) with hσ
  have hσ2 : σ ^ 2 = dot w w := sq_sqrt (dot_self_nonneg w)
  have hσt' : t ≤ σ := le_sqrt_of_sq_le hσt
  have hσ0 : 0 < σ := ht.trans_le hσt'
  set Q := Ex fun x => exp |lin (hat b) x| / (1 + lin k x ^ 2) with hQ
  have hQ0 : 0 ≤ Q := Ex_nonneg fun x => by positivity
  have hQ1 : Q ≤ Cs / √N := by rw [le_div_iff₀ hs, mul_comm]; exact h3
  have hβ : √(dot b b) ≤ η * t := by rw [← sqrt_sq (by positivity : 0 ≤ η * t)]; exact sqrt_le_sqrt hbη
  have hpt : ∀ x, |lin l x| - 100 * η * (exp |lin (hat b) x| / (1 + lin k x ^ 2)) ≤ Real.sign (lin (l + b) x) * lin l x ∧
      Real.sign (lin l x) * lin w x - 1600 * η * t * (exp |lin (hat b) x| / (1 + lin k x ^ 2)) ≤ Real.sign (lin (l + b) x) * lin w x := fun x => by
    obtain ⟨j, hj, hj2⟩ := hint x
    have := one_point (c := c) hj2 ht ht' (pair_vals hu x) (lin_hat b x) (sqrt_nonneg _) hη0 hη1 hβ hc0 hc2 hc1
    have e1 : (j : ℝ) + t * lin u x = lin l x := by rw [hldef, lin_add, lin_smul, hj]
    have e2 : c * lin l x - j = lin w x := by rw [hwdef, lin_sub, lin_smul, hj]
    rw [e1, e2, ← lin_add, ← hj] at this
    exact this
  -- the first term
  have hcl : (Ex fun x => |lin (c • l) x|) ^ 2 / dot (c • l) (c • l) = (Ex fun x => |lin l x|) ^ 2 / dot l l := by
    have : ∀ x, |lin (c • l) x| = c * |lin l x| := fun x => by rw [lin_smul, abs_mul, abs_of_pos hc0]
    have hl0 : 0 < dot l l := by linarith
    rw [Ex_congr this, Ex_mul_left, dot_smul_left, dot_smul_right]; field_simp
  rw [hcl] at h1
  have f1 := Ex_mono fun x => (hpt x).1
  rw [Ex_sub, Ex_mul_left] at f1
  have t1 := sq_loss (E := 100 * η * Cs) hN f1 (Ex_nonneg fun x => abs_nonneg _) (by positivity) (by
    calc _ ≤ 100 * η * (Cs / √N) := by gcongr
      _ = _ := by ring) hl (by
    have := Ex_cs (fun _ : Cube n => (1 : ℝ)) fun x => |lin l x|
    simp only [one_mul, one_pow, Ex_const, sq_abs] at this
    refine this.trans (le_of_eq ?_)
    rw [← Ex_lin_mul]; exact Ex_congr fun x => sq _)
  -- the second term
  set h := Ex fun x => H 0 (lin w x) with hh
  have hV : Ex (fun x => lin w x ^ 2) = σ ^ 2 := by rw [hσ2, ← Ex_lin_mul]; exact Ex_congr fun x => sq _
  have hsd : Ex (fun x => sd 0 (lin w x) ^ 2) = σ ^ 2 + 1 - 2 * h := by
    have : ∀ x, sd 0 (lin w x) ^ 2 = lin w x ^ 2 + 1 - 2 * H 0 (lin w x) := fun x => by simp only [H, ite_true]; ring
    rw [Ex_congr this, Ex_sub, Ex_add, Ex_const, Ex_mul_left, hV]
  have hlow : σ / √2 ≤ h := (szarek w).trans (Ex_mono fun x => H_ge_abs _)
  have hupp : h ≤ 2 * σ := by
    have g1 : h ≤ Ex (fun x => |lin w x|) + σ ^ 2 := by rw [← hV, ← Ex_add]; exact Ex_mono fun x => H_le _
    have g2 : Ex (fun x => |lin w x|) ≤ σ := by
      refine le_of_sq_le_sq ?_ hσ0.le
      have := Ex_cs (fun _ : Cube n => (1 : ℝ)) fun x => |lin w x|
      simp only [one_mul, one_pow, Ex_const, sq_abs] at this
      rwa [hV] at this
    nlinarith
  have f2 := mul_le_mul_of_nonneg_left (Ex_mono fun x => (hpt x).2) hs.le
  rw [Ex_sub, Ex_mul_left] at f2
  have t2 := second_loss (z := Ex fun x => Real.sign (lin (l + b) x) * lin w x) (g := h - σ ^ 2 - 1 / 10000 * σ) (c := 1600 * η * Cs)
    hN hσ0 (by positivity) (by nlinarith) (by
      rw [← hσ2] at h2
      have : √N * (1600 * η * t * Q) ≤ 1600 * η * Cs * σ := by
        calc _ = 1600 * η * t * (√N * Q) := by ring
          _ ≤ 1600 * η * σ * Cs := by gcongr
          _ = _ := by ring
      rw [mul_sub] at f2
      linarith)
  have t4 := two_terms hσ0 (hσ2.trans_le hσS) hlow hupp (show (0 : ℝ) ≤ 1 / 10000 by norm_num)
  -- the third term
  have t6 := third_num hN h5
  have hB3 := W_ge3 (l + b) l w b (by rw [dot_comm]; exact hwl) (by rw [dot_comm, hldef, dot_add_right, dot_smul_right, hbk, hbu]; ring)
    (by rw [dot_comm, hwdef, dot_sub_right, dot_smul_right, hldef, dot_add_right, dot_smul_right, hbk, hbu]; ring)
  rw [hat_weight hb, ← hσ2] at hB3
  refine le_trans ?_ hB3
  rw [hsd] at h1
  exact one_combine hN h1 t1 t2 t6 t4

/-- The normal form: `k + t u + b`, `b` orthogonal to `k` and `u`, `|b| ≤ η t`; `t` may tend to `0`. -/
theorem case_one (B : ℝ) : ∃ C, ∀ η ∈ Set.Ioc (0 : ℝ) (1 / 100), ∀ (n : ℕ → ℕ) (L : Lat n), L.B ≤ B → L.p = 0 →
    ∀ (u b : ∀ m, Fin (n m) → ℝ) (t : ℕ → ℝ),
    (∀ m, IsPair (u m) ∧ 0 < t m ∧ t m ≤ 3 / 5 ∧ dot (b m) (L.kr m) = 0 ∧ dot (b m) (u m) = 0 ∧
      dot (b m) (b m) ≤ (η * t m) ^ 2 ∧ ∀ x, lin (L.kr m + t m • u m + b m) x ≠ 0) →
    ∀ᶠ m in atTop, k0 ^ 2 * (1 + ((L.b4 m - 1) / 6 + 1 / 10 - C * η) / L.N m) ≤ W (L.kr m + t m • u m + b m) := by
  obtain ⟨Cs, hCs, hsum⟩ := Lat.sum_moment B
  have hk := k0_pos
  refine ⟨(400 + 6400) * Cs / k0 ^ 2, fun η hη n L hB hp u b t h => ?_⟩
  have hη0 := hη.1
  have hη1 : η ≤ 1 := by linarith [hη.2]
  set l : ∀ m, Fin (n m) → ℝ := fun m => L.kr m + t m • u m with hl
  set c : ℕ → ℝ := fun m => dot (L.kr m) (l m) / dot (l m) (l m) with hc
  set w : ∀ m, Fin (n m) → ℝ := fun m => c m • l m - L.kr m with hw
  have hkw : ∀ m, L.kr m + w m = c m • l m := fun m => by simp only [hw]; rw [add_sub_cancel]
  have hwl : ∀ m, dot (w m) (l m) = 0 := fun m => (proj_facts (L.kr m) (l m)).1
  have hw0 : ∀ m, dot (w m) (L.kr m + w m) = 0 := fun m => by rw [hkw, dot_smul_right, hwl, mul_zero]
  have hwS : ∀ m, dot (w m) (w m) ≤ 18 / 25 := fun m => by
    refine (proj_facts (L.kr m) (l m)).2.1.trans ?_
    obtain ⟨h1, h2, h3, -⟩ := h m
    simp only [hl]; rw [add_sub_cancel_left, dot_smul_left, dot_smul_right, h1.dot_self]; nlinarith
  have horth : L.Orth w := fun ε hε => by
    filter_upwards [L.sqrtN_top.eventually_ge_atTop (1 / ε)] with m hm
    have h1 : dot (w m) (L.kr m) = -dot (w m) (w m) := by have := hw0 m; rw [dot_add_right] at this; linarith
    have h2 := dot_self_nonneg (w m)
    rw [h1, abs_neg, abs_of_nonneg h2]
    have h3 : 1 ≤ ε * √(L.N m) := by rwa [div_le_iff₀ hε, mul_comm] at hm
    have h4 : √(dot (w m) (w m)) ≤ 1 := by
      rw [sqrt_le_left zero_le_one, one_pow]; linarith [hwS m]
    calc dot (w m) (w m) = √(dot (w m) (w m)) * √(dot (w m) (w m)) := (mul_self_sqrt h2).symm
      _ ≤ 1 * √(dot (w m) (w m)) := by gcongr
      _ ≤ _ := by gcongr
  filter_upwards [L.excess_a w (18 / 25) hwS horth (1 / 10000) (by norm_num), L.excess_b hp w (18 / 25) hwS hw0 (1 / 10000) (by norm_num),
    hsum n L hB, L.N_top.eventually_ge_atTop 100, L.entry_small (1 / 20) (by norm_num),
    one_third L hp u b t (fun m => ⟨(h m).1, (h m).2.1, (h m).2.2.1, (h m).2.2.2.1, (h m).2.2.2.2.1, (h m).2.2.2.2.2.2⟩) (k0 / 10000) (by positivity)]
    with m h1 h2 h3 hN1 h4 ⟨hb, h5⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, -⟩ := h m
  have hN : 0 < L.N m := by linarith
  obtain ⟨q1, q2, q3, q4, q5⟩ := w0_facts (L.kr m) (u m) g1.dot_self (L.N_eq m).symm hN1 g2 g3
    ((g1.abs_dot_le h4).trans (le_of_eq (by ring)))
  rw [hkw, hp] at h1
  have h2' := h2 (fun x => Real.sign (lin (l m) x)) (fun x => abs_sign_le _) fun x => by
    rw [hkw, lin_smul, abs_mul, abs_of_pos q2, mul_left_comm, sign_mul_self']
  refine one_final (L.kr m) (u m) (b m) (c := c m) g1 g2 g3 g4 g5 g6 hη0 hη1 hCs hN (fun x => ?_) q1 q2 q3 q4 (hwl m) q5 (hwS m) h1 h2'
    (h3 (hat (b m)) (hat_self_le _)) hb h5
  obtain ⟨j, hj, hj2⟩ := lin_int' (L.k m) x
  exact ⟨j, hj, by rw [hj2, L.par m, hp]; rfl⟩

end Halfspace
