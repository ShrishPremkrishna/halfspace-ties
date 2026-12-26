import Half.Excess
import Half.Szarek
import Half.TieTools
import Half.TieAlg

/-! # Breaking the ties of four or more halves -/

namespace Halfspace

open Real Filter Topology Finset

/-! ### The values of a form with entries `± 1/2` -/

lemma pm_sum {ι : Type*} (A : Finset ι) (e : ι → ℝ) (he : ∀ i ∈ A, e i = 1 ∨ e i = -1) :
    ∃ r : ℕ, r ≤ A.card ∧ ∑ i ∈ A, e i = A.card - 2 * r ∧ ∏ i ∈ A, e i = (-1) ^ r := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a A ha ih =>
    obtain ⟨r, h1, h2, h3⟩ := ih fun i hi => he i (mem_insert_of_mem hi)
    rw [sum_insert ha, prod_insert ha, card_insert_of_notMem ha, h2, h3]
    rcases he a (mem_insert_self _ _) with h | h
    · exact ⟨r, by omega, by rw [h]; push_cast; ring, by rw [h, one_mul]⟩
    · exact ⟨r + 1, by omega, by rw [h]; push_cast; ring, by rw [h, pow_succ]; ring⟩

lemma neg_one_pow_eq_iff (r s : ℕ) : ((-1 : ℝ) ^ r = (-1) ^ s) ↔ r % 2 = s % 2 := by
  rcases Nat.even_or_odd r with hr | hr <;> rcases Nat.even_or_odd s with hs | hs <;> rw [hr.neg_one_pow, hs.neg_one_pow]
  · have := Nat.even_iff.1 hr; have := Nat.even_iff.1 hs; simp; omega
  · have := Nat.even_iff.1 hr; have := Nat.odd_iff.1 hs; norm_num; omega
  · have := Nat.odd_iff.1 hr; have := Nat.even_iff.1 hs; norm_num; omega
  · have := Nat.odd_iff.1 hr; have := Nat.odd_iff.1 hs; simp; omega

/-- The values are integers, and their parity is a product of signs. -/
lemma half_vals {n : ℕ} {A : Finset (Fin n)} {v : Fin n → ℝ} (hv : IsHalf A v) (he : Even A.card) (p : Fin 2) :
    ∃ ν : ℝ, (ν = 1 ∨ ν = -1) ∧ ∀ x : Cube n, ∃ y : ℤ, lin v x = y ∧ |y| ≤ A.card ∧ (y % 2 = ((p : ℕ) : ℤ) ↔ ∏ i ∈ A, sg (x i) = ν) := by
  obtain ⟨h, hh⟩ := he
  have h2 : ∀ i ∈ A, 2 * v i = 1 ∨ 2 * v i = -1 := fun i hi => by rcases hv.1 i hi with h | h <;> rw [h] <;> norm_num
  obtain ⟨r0, -, -, hs⟩ := pm_sum A (fun i => 2 * v i) h2
  refine ⟨(-1) ^ r0 * (-1) ^ (h + (p : ℕ)), ?_, fun x => ?_⟩
  · rw [← pow_add]; exact neg_one_pow_eq_or ℝ _
  have h3 : ∀ i ∈ A, 2 * v i * sg (x i) = 1 ∨ 2 * v i * sg (x i) = -1 := fun i hi => by
    rcases h2 i hi with h | h <;> rw [h] <;> cases x i <;> simp [sg]
  obtain ⟨r, a1, a2, a3⟩ := pm_sum A (fun i => 2 * v i * sg (x i)) h3
  rw [prod_mul_distrib, hs] at a3
  have e1 : lin v x = (∑ i ∈ A, 2 * v i * sg (x i)) / 2 := by
    rw [lin, sum_div, ← sum_subset (subset_univ A) fun i _ hi => by rw [hv.2 i hi, zero_mul]]
    exact sum_congr rfl fun i _ => by ring
  refine ⟨(h : ℤ) - r, ?_, ?_, ?_⟩
  · rw [e1, a2, hh]; push_cast; ring
  · rw [abs_le]; constructor <;> omega
  · have hsq : ((-1 : ℝ) ^ r0) * (-1) ^ r0 = 1 := by rw [← mul_pow]; norm_num
    have e2 : ∏ i ∈ A, sg (x i) = (-1) ^ r0 * (-1) ^ r := by rw [← a3, ← mul_assoc, hsq, one_mul]
    rw [e2, mul_right_inj' (pow_ne_zero _ (by norm_num)), neg_one_pow_eq_iff]
    have := p.2
    omega

lemma sd_int (p : Fin 2) (y : ℤ) : sd p y ^ 2 = if y % 2 = ((p : ℕ) : ℤ) then 1 else 0 := by
  have hf : ⌊(y : ℝ) / 2⌋ = y / 2 := by
    rw [Int.floor_eq_iff]
    have h1 : 2 * ((y / 2 : ℤ) : ℝ) ≤ y := by exact_mod_cast (by omega : 2 * (y / 2) ≤ y)
    have h2 : (y : ℝ) < 2 * ((y / 2 : ℤ) : ℝ) + 2 := by exact_mod_cast (by omega : y < 2 * (y / 2) + 2)
    constructor <;> linarith
  have h12 := Int.emod_two_eq_zero_or_one y
  have hd := Int.mul_ediv_add_emod y 2
  have hp := p.2
  unfold sd
  by_cases h0 : p = 0
  · subst h0
    simp only [ite_true, hf]
    rcases h12 with h | h
    · have e : (y : ℝ) = 2 * ((y / 2 : ℤ) : ℝ) := by exact_mod_cast (by omega : y = 2 * (y / 2))
      rw [ite_eq_left (by simpa using h)]
      nth_rw 1 [e]; norm_num
    · have e : (y : ℝ) = 2 * ((y / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast (by omega : y = 2 * (y / 2) + 1)
      rw [ite_eq_right (by simp [h])]
      nth_rw 1 [e]; norm_num
  · have h1 : p = 1 := by omega
    subst h1
    simp only [one_ne_zero, ite_false]
    rcases h12 with h | h
    · have e : (y : ℝ) = 2 * ((y / 2 : ℤ) : ℝ) := by exact_mod_cast (by omega : y = 2 * (y / 2))
      rw [ite_eq_right (by simp [h]), e, mul_div_cancel_left₀ _ (by norm_num), round_intCast]; norm_num
    · have e : (y : ℝ) = 2 * ((y / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast (by omega : y = 2 * (y / 2) + 1)
      have hr : round ((y : ℝ) / 2) = y / 2 + 1 := by
        rw [round_eq, Int.floor_eq_iff, e]; push_cast; constructor <;> linarith
      rw [ite_eq_left (by simpa using h), hr]; push_cast
      nth_rw 1 [e]
      rw [show 2 * ((y / 2 : ℤ) : ℝ) + 1 - 2 * (((y / 2 : ℤ) : ℝ) + 1) = -1 by ring]; norm_num

/-- A nonempty product of signs takes both values with probability `1/2`. -/
lemma prod_sg_half {n : ℕ} {A : Finset (Fin n)} (hA : A.Nonempty) {ν : ℝ} (hν : ν = 1 ∨ ν = -1) :
    Ex (fun x => if ∏ i ∈ A, sg (x i) = ν then (1 : ℝ) else 0) = 1 / 2 := by
  have h0 : Ex (fun x : Cube n => ∏ i ∈ A, sg (x i)) = 0 := by
    obtain ⟨i, hi⟩ := hA
    have : ∀ x : Cube n, ∏ i ∈ A, sg (x i) = ∏ i, (fun i b => if i ∈ A then sg b else 1) i (x i) := fun x => by
      rw [prod_ite_mem, univ_inter]
    rw [Ex_congr this, Ex_prod fun i b => if i ∈ A then sg b else 1]
    refine prod_eq_zero (mem_univ i) ?_
    simp [hi, sg]
  have h1 : ∀ x : Cube n, (if ∏ i ∈ A, sg (x i) = ν then (1 : ℝ) else 0) = (1 + ν * ∏ i ∈ A, sg (x i)) / 2 := fun x => by
    obtain ⟨r, -, -, h⟩ := pm_sum A (fun i => sg (x i)) fun i _ => by cases x i <;> simp [sg]
    rw [h]
    rcases neg_one_pow_eq_or ℝ r with h | h <;> rcases hν with h' | h' <;> rw [h, h'] <;> norm_num
  rw [Ex_congr h1, Ex_div, Ex_add, Ex_const, Ex_mul_left, h0]; norm_num

lemma half_dot {n : ℕ} {A : Finset (Fin n)} {v : Fin n → ℝ} (hv : IsHalf A v) : dot v v = A.card / 4 := by
  rw [dot_self_eq, ← sum_subset (subset_univ A) fun i _ hi => by rw [hv.2 i hi]; norm_num,
    sum_congr rfl (g := fun _ => (1 / 4 : ℝ)) fun i hi => by rcases hv.1 i hi with h | h <;> rw [h] <;> norm_num, sum_const, nsmul_eq_mul]
  ring

lemma half_dot_le {n : ℕ} {A : Finset (Fin n)} {v k : Fin n → ℝ} (hv : IsHalf A v) {q : ℝ} (hk : ∀ i, |k i| ≤ q) : |dot v k| ≤ A.card * q := by
  rw [dot, ← sum_subset (subset_univ A) fun i _ hi => by rw [hv.2 i hi, zero_mul]]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => q) fun i hi => ?_).trans (by rw [sum_const, nsmul_eq_mul]))
  rw [abs_mul]
  have h1 : |v i| = 1 / 2 := by rcases hv.1 i hi with h | h <;> rw [h] <;> norm_num [abs_of_pos]
  rw [h1]; linarith [hk i, abs_nonneg (k i)]

/-- The loss where the sign changes. -/
lemma flip_loss_two {K V B y β : ℝ} {k0 v0 : ℤ} (hK : K = k0) (hV : V = v0) {M : ℝ} (hM : |V| ≤ M) (hB : B = β * y) (hβ : 0 ≤ β) (hβ' : β ≤ 1) :
    |B| * (if |K + V| ≤ |B| ∧ K + V ≠ 0 then 1 else 0) ≤ β * (6 * (3 + 2 * M ^ 2)) * (exp |y| / (1 + K ^ 2)) := by
  have hr : 0 ≤ β * (6 * (3 + 2 * M ^ 2)) * (exp |y| / (1 + K ^ 2)) := by positivity
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    have h3 : 1 ≤ |K + V| := by
      rw [hK, hV] at h2 ⊢
      have : (k0 + v0 : ℤ) ≠ 0 := by intro h; exact h2 (by exact_mod_cast h)
      have := Int.one_le_abs this
      exact_mod_cast this
    have h4 : 1 ≤ (K + V) ^ 2 := by rw [← sq_abs]; exact one_le_pow₀ h3
    have h5 : (K + V) ^ 2 ≤ B ^ 2 := by rw [← sq_abs, ← sq_abs B]; gcongr
    have h6 : V ^ 2 ≤ M ^ 2 := by rw [← sq_abs V]; gcongr
    have h7 : 1 + K ^ 2 ≤ (3 + 2 * M ^ 2) * B ^ 2 := by
      have : K ^ 2 ≤ 2 * (K + V) ^ 2 + 2 * V ^ 2 := by nlinarith [sq_nonneg (K + 2 * V)]
      nlinarith [mul_nonneg (sq_nonneg M) (sub_nonneg.2 (h4.trans h5))]
    have h8 : |B| ^ 3 ≤ β * (6 * exp |y|) := by
      rw [hB, abs_mul, abs_of_nonneg hβ, mul_pow]
      have : β ^ 3 ≤ β := by nlinarith [mul_nonneg hβ hβ, mul_nonneg hβ (sub_nonneg.2 hβ')]
      gcongr; exact cube_le_six_exp y
    rw [mul_one, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc |B| * (1 + K ^ 2) ≤ |B| * ((3 + 2 * M ^ 2) * B ^ 2) := by gcongr
      _ = (3 + 2 * M ^ 2) * |B| ^ 3 := by rw [← sq_abs B]; ring
      _ ≤ (3 + 2 * M ^ 2) * (β * (6 * exp |y|)) := by gcongr
      _ = _ := by ring
  · rw [mul_zero]; exact hr

variable {n : ℕ → ℕ}

/-- The mean of the third direction in the case II. -/
lemma two_third (L : Lat n) (M : ℕ) (A : ∀ m, Finset (Fin (n m))) (v b : ∀ m, Fin (n m) → ℝ)
    (h : ∀ m, IsHalf (A m) (v m) ∧ Even (A m).card ∧ 4 ≤ (A m).card ∧ (A m).card ≤ M ∧ dot (b m) (L.kr m + v m) = 0 ∧
      ∀ x, lin (L.kr m + v m + b m) x ≠ 0) : ∀ δ > 0, ∀ᶠ m in atTop, b m ≠ 0 ∧
    k0 * (1 / 5) - 3 * δ ≤ √(L.N m) * Ex fun x => Real.sign (lin (L.kr m + v m + b m) x) * lin (hat (b m)) x := by
  intro δ hδ
  have hA : ∀ m, (A m).card ≤ M := fun m => (h m).2.2.2.1
  choose ν hν hval using fun m => half_vals (h m).1 (h m).2.1 L.p
  choose Y hY1 hY2 hY3 using hval
  have hMc : ∀ m, dot (v m) (v m) ≤ M := fun m => by
    rw [half_dot (h m).1]
    have : ((A m).card : ℝ) ≤ M := by exact_mod_cast hA m
    linarith [(Nat.cast_nonneg (A m).card : (0 : ℝ) ≤ (A m).card)]
  have hbk : ∀ m, dot (hat (b m)) (L.kr m) + dot (hat (b m)) (v m) = 0 := fun m => by
    rw [hat_dot, hat_dot, ← mul_add, ← dot_add_right, (h m).2.2.2.2.1, mul_zero]
  have hbv : ∀ m, |dot (hat (b m)) (v m)| ≤ √M := fun m => by
    refine (abs_dot_le _ _).trans ?_
    calc _ ≤ √1 * √M := by gcongr; exacts [hat_self_le _, hMc m]
      _ = _ := by rw [sqrt_one, one_mul]
  have ho : Tendsto (fun m => dot (hat (b m)) (L.kr m) / √(L.N m)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun m => ?_) (L.sqrtN_top.const_div_atTop √M)
    have : dot (hat (b m)) (L.kr m) = -dot (hat (b m)) (v m) := by linarith [hbk m]
    rw [norm_div, norm_eq_abs, norm_eq_abs, abs_of_nonneg (sqrt_nonneg _), this, abs_neg]
    gcongr; exact hbv m
  have hdep : ∀ m (φ : ℝ → ℝ), DepOn (A m) fun x => φ (lin (v m) x) := fun m φ x x' hx => by
    simp only; rw [lin_dep (h m).1.2 hx]
  have g1 := good_abs L (fun m => hat (b m)) (fun m => hat_self_le _) ho hA
  have g2 := good_id L (fun m => hat (b m)) (fun m => hat_self_le _) ho hA
  have g0 := good_one L hA
  have F1 : ∀ (m : ℕ) (j : ℤ) (x : Cube (n m)), |if lin (v m) x = -(j : ℝ) then (1 : ℝ) else 0| ≤ 1 := fun m j x => by split_ifs <;> simp
  have F2 : ∀ (m : ℕ) (j : ℤ) (x : Cube (n m)), |Real.sign (j + lin (v m) x) - Real.sign j| ≤ 2 := fun m j x => by
    have hs : ∀ r : ℝ, |Real.sign r| ≤ 1 := fun r => by rcases Real.sign_apply_eq r with h | h | h <;> rw [h] <;> norm_num
    exact (abs_sub _ _).trans (by linarith [hs (j + lin (v m) x), hs j])
  have e1 := slice_dep L hA g1 M 1 (fun m j x => if lin (v m) x = -(j : ℝ) then 1 else 0) F1 (fun m j => hdep m fun r => if r = -(j : ℝ) then 1 else 0) δ hδ
  have e0 := slice_dep L hA g0 M 1 (fun m j x => if lin (v m) x = -(j : ℝ) then 1 else 0) F1 (fun m j => hdep m fun r => if r = -(j : ℝ) then 1 else 0)
    (k0 / 4) (by have := k0_pos; positivity)
  have e2 := slice_dep L hA g2 M 2 (fun m j x => Real.sign (j + lin (v m) x) - Real.sign j) F2 (fun m j => hdep m fun r => Real.sign (j + r) - Real.sign j) δ hδ
  have e3 := L.sign_lin (fun m => hat (b m)) (fun m => hat_self_le _) ho δ hδ
  filter_upwards [e0, e1, e2, e3, L.N_pos] with m a0 a1 a2 a3 hN
  have hs := sqrt_pos.2 hN
  have hKint : ∀ x, ∃ l : ℤ, lin (L.kr m) x = l := fun x => by
    obtain ⟨l, hl, -⟩ := lin_int' (L.k m) x; exact ⟨l, hl⟩
  have hYM : ∀ x, |Y m x| ≤ (M : ℤ) := fun x => (hY2 m x).trans (by exact_mod_cast hA m)
  have hp01 : ((L.p : ℕ) : ℤ) = 0 ∨ ((L.p : ℕ) : ℤ) = 1 := by have := L.p.2; omega
  -- the sums over `j`
  have s1 : ∀ x, ∑ j ∈ Icc (-(M : ℤ)) M, (if lin (v m) x = -(j : ℝ) then (1 : ℝ) else 0) * (if lin (L.kr m) x = j then 1 else 0)
      = if lin (L.kr m + v m) x = 0 then 1 else 0 := fun x => by
    obtain ⟨l, hl⟩ := hKint x
    rw [hl, sum_pick, lin_add, hl, hY1 m x]
    have : (l : ℝ) + Y m x = 0 ↔ (Y m x : ℝ) = -(l : ℝ) := by constructor <;> intro h <;> linarith
    simp only [this]
    split_ifs with h1 h2 h2
    · rfl
    · rfl
    · exfalso; have h3 : Y m x = -l := by exact_mod_cast h2
      have := hYM x; rw [h3, abs_neg] at this; exact h1 this
    · rfl
  have s2 : ∀ x, ∑ j ∈ (Icc (-(M : ℤ)) M).filter (fun j => j % 2 = ((L.p : ℕ) : ℤ)), (if lin (v m) x = -(j : ℝ) then (1 : ℝ) else 0)
      = if ∏ i ∈ A m, sg (x i) = ν m then 1 else 0 := fun x => by
    have : ∀ j : ℤ, (if lin (v m) x = -(j : ℝ) then (1 : ℝ) else 0) = if j = -Y m x then 1 else 0 := fun j => by
      rw [hY1 m x]
      have : (Y m x : ℝ) = -(j : ℝ) ↔ j = -Y m x := by
        constructor
        · intro h; have : Y m x = -j := by exact_mod_cast h
          omega
        · rintro rfl; push_cast; ring
      simp only [this]
    simp only [this, sum_ite_eq', mem_filter, mem_Icc, ← hY3 m x]
    have h1 := abs_le.1 (hYM x)
    have : (-(M : ℤ) ≤ -Y m x ∧ -Y m x ≤ M) ∧ -Y m x % 2 = ((L.p : ℕ) : ℤ) ↔ Y m x % 2 = ((L.p : ℕ) : ℤ) := by
      constructor
      · rintro ⟨-, h⟩; omega
      · intro h; exact ⟨⟨by omega, by omega⟩, by omega⟩
    simp only [this]
  have s3 : ∀ x, ∑ j ∈ Icc (-(M : ℤ)) M, (Real.sign (j + lin (v m) x) - Real.sign j) * (if lin (L.kr m) x = j then 1 else 0)
      = Real.sign (lin (L.kr m + v m) x) - Real.sign (lin (L.kr m) x) := fun x => by
    obtain ⟨l, hl⟩ := hKint x
    rw [hl, sum_pick, lin_add, hl, hY1 m x]
    split_ifs with h1
    · rfl
    · have h2 := hYM x
      have h3 : (l + Y m x).sign = l.sign := by
        have h2' := abs_le.1 h2
        rcases lt_or_ge l 0 with h | h
        · rw [abs_of_neg h] at h1
          rw [Int.sign_eq_neg_one_of_neg h, Int.sign_eq_neg_one_of_neg (by omega)]
        · rw [abs_of_nonneg h] at h1
          rw [Int.sign_eq_one_of_pos (by omega : 0 < l), Int.sign_eq_one_of_pos (by omega)]
      rw [← Int.cast_add, Real.sign_intCast, Real.sign_intCast, h3, sub_self]
  have s4 : ∀ x, ∑ j ∈ (Icc (-(M : ℤ)) M).filter (fun j => j % 2 = ((L.p : ℕ) : ℤ)), (Real.sign (j + lin (v m) x) - Real.sign j) = lin (v m) x := fun x => by
    have h1 := sign_sum _ hp01 M (Y m x) (hYM x)
    rw [hY1 m x]
    calc _ = ((∑ j ∈ (Icc (-(M : ℤ)) M).filter (fun j => j % 2 = ((L.p : ℕ) : ℤ)), ((j + Y m x).sign - j.sign) : ℤ) : ℝ) := by
          push_cast
          refine sum_congr rfl fun j _ => ?_
          rw [← Int.cast_add, Real.sign_intCast, Real.sign_intCast]
      _ = _ := by rw [h1]
  simp only [s1, s2, one_mul] at a0
  simp only [s1, s2] at a1
  simp only [s3, s4] at a2
  have hne : (A m).Nonempty := card_pos.1 (by have := (h m).2.2.1; omega)
  -- `b` is not zero
  have hb : b m ≠ 0 := by
    intro hb
    rw [prod_sg_half hne (hν m)] at a0
    have h1 := (abs_le.1 a0).1
    have h2 : Ex (fun x => if lin (L.kr m + v m) x = 0 then (1 : ℝ) else 0) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at h1; linarith [k0_pos]
    obtain ⟨x, hx⟩ := exists_of_Ex_ne_zero h2
    have h3 : lin (L.kr m + v m) x = 0 := by by_contra h; exact hx (ite_eq_right h)
    have h4 := (h m).2.2.2.2.2 x
    rw [hb, add_zero] at h4; exact h4 h3
  refine ⟨hb, ?_⟩
  have hcond := cond_lower (A m) (h m).2.2.1 (ν m) (hν m) (hat (b m)) (hat_self hb)
  have hpt : ∀ x, lin (hat (b m)) x * (Real.sign (lin (L.kr m + v m) x) - Real.sign (lin (L.kr m) x)) + Real.sign (lin (L.kr m) x) * lin (hat (b m)) x
      + |lin (hat (b m)) x| * (if lin (L.kr m + v m) x = 0 then 1 else 0)
      ≤ Real.sign (lin (L.kr m + v m + b m) x) * lin (hat (b m)) x := fun x => by
    have h1 := tie_hat (L.kr m + v m) hb x ((h m).2.2.2.2.2 x)
    linarith
  have h5 := mul_le_mul_of_nonneg_left (Ex_mono hpt) hs.le
  rw [Ex_add, Ex_add, mul_add, mul_add] at h5
  rw [Ex_lin_mul] at a2
  have h6 := mul_le_mul_of_nonneg_left hcond k0_pos.le
  have h7 : k0 * dot (hat (b m)) (L.kr m) + k0 * dot (hat (b m)) (v m) = 0 := by rw [← mul_add, hbk m, mul_zero]
  have b1 := (abs_le.1 a1).1
  have b2 := (abs_le.1 a2).1
  have b3 := (abs_le.1 a3).1
  linarith

/-- The normal form: `k + v + b`, `v` with an even number of entries `± 1/2`, `b` orthogonal to `k + v`, `|b| ≤ η`. -/
theorem case_two (B : ℝ) (M : ℕ) : ∃ C, ∀ η ∈ Set.Ioc (0 : ℝ) (1 / 100), ∀ (n : ℕ → ℕ) (L : Lat n), L.B ≤ B →
    ∀ (A : ∀ m, Finset (Fin (n m))) (v b : ∀ m, Fin (n m) → ℝ),
    (∀ m, IsHalf (A m) (v m) ∧ Even (A m).card ∧ 4 ≤ (A m).card ∧ (A m).card ≤ M ∧ dot (b m) (L.kr m + v m) = 0 ∧
      dot (b m) (b m) ≤ η ^ 2 ∧ ∀ x, lin (L.kr m + v m + b m) x ≠ 0) →
    ∀ᶠ m in atTop, k0 ^ 2 * (1 + ((L.b4 m - 1) / 6 + 1 / 25 - C * η) / L.N m) ≤ W (L.kr m + v m + b m) := by
  obtain ⟨Cs, hCs, hsum⟩ := Lat.sum_moment B
  set E0 : ℝ := 2 * (6 * (3 + 2 * (M : ℝ) ^ 2)) * Cs with hE0
  have hk := k0_pos
  refine ⟨4 * E0 / k0 ^ 2 + 2, fun η hη n L hB A v b h => ?_⟩
  have hη0 := hη.1
  have hη1 : η ≤ 1 := by linarith [hη.2]
  have hMc : ∀ m, dot (v m) (v m) ≤ M := fun m => by
    rw [half_dot (h m).1]
    have : ((A m).card : ℝ) ≤ M := by exact_mod_cast (h m).2.2.2.1
    linarith [(Nat.cast_nonneg (A m).card : (0 : ℝ) ≤ (A m).card)]
  have hv1 : ∀ m, 1 ≤ dot (v m) (v m) := fun m => by
    rw [half_dot (h m).1]
    have : (4 : ℝ) ≤ (A m).card := by exact_mod_cast (h m).2.2.1
    linarith
  have hvk : ∀ ε > 0, ∀ᶠ m in atTop, |dot (v m) (L.kr m)| ≤ ε * √(L.N m) := fun ε hε => by
    filter_upwards [L.entry_small (ε / (M + 1)) (by positivity)] with m hm
    have : ((A m).card : ℝ) ≤ M := by exact_mod_cast (h m).2.2.2.1
    have hs := sqrt_nonneg (L.N m)
    calc _ ≤ (A m).card * (ε / (M + 1) * √(L.N m)) := half_dot_le (h m).1 hm
      _ ≤ (M + 1) * (ε / (M + 1) * √(L.N m)) := by gcongr; linarith
      _ = _ := by field_simp
  have horth : L.Orth v := fun ε hε => by
    filter_upwards [hvk ε hε] with m hm
    refine hm.trans (le_mul_of_one_le_right (by positivity) (one_le_sqrt.2 (hv1 m)))
  filter_upwards [L.excess_a v M hMc horth η hη0, hsum n L hB, L.N_top.eventually_ge_atTop 1, hvk (1 / 4) (by norm_num),
    two_third L M A v b (fun m => ⟨(h m).1, (h m).2.1, (h m).2.2.1, (h m).2.2.2.1, (h m).2.2.2.2.1, (h m).2.2.2.2.2.2⟩) (k0 * η / 20) (by positivity)]
    with m h1 h2 hN1 h3 ⟨hb, h4⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h m
  have hN : 0 < L.N m := by linarith
  have hs := sqrt_pos.2 hN
  have hss := mul_self_sqrt hN.le
  set f : Cube (n m) → ℝ := fun x => Real.sign (lin (L.kr m + v m + b m) x) with hf
  -- the length of `k + v`
  have hl : L.N m / 4 ≤ dot (L.kr m + v m) (L.kr m + v m) := by
    rw [dot_add_self, ← L.N_eq, dot_comm]
    have : √(L.N m) ≤ L.N m := by
      have : 1 ≤ √(L.N m) := one_le_sqrt.2 hN1
      nlinarith
    linarith [(abs_le.1 h3).1, hv1 m]
  -- the rounding error of `v`
  obtain ⟨ν, hν, hval⟩ := half_vals c1 c2 L.p
  have hsd : Ex (fun x => sd L.p (lin (v m) x) ^ 2) = 1 / 2 := by
    rw [← prod_sg_half (card_pos.1 (by omega : 0 < (A m).card)) hν]
    refine Ex_congr fun x => ?_
    obtain ⟨y, y1, -, y3⟩ := hval x
    rw [y1, sd_int]; simp only [y3]
  rw [hsd] at h1
  -- the first term
  have hβ0 : 0 ≤ √(dot (b m) (b m)) := sqrt_nonneg _
  have hβ : √(dot (b m) (b m)) ≤ η := by rw [← sqrt_sq hη0.le]; exact sqrt_le_sqrt c6
  have hloss : ∀ x, |lin (L.kr m + v m) x| - 2 * (η * (6 * (3 + 2 * (M : ℝ) ^ 2)) * (exp |lin (hat (b m)) x| / (1 + lin (L.kr m) x ^ 2)))
      ≤ f x * lin (L.kr m + v m) x := fun x => by
    have g1 := flip_ineq (lin (L.kr m + v m) x) (lin (b m) x)
    rw [← lin_add] at g1
    refine le_trans ?_ g1
    obtain ⟨l, hl', -⟩ := lin_int' (L.k m) x
    obtain ⟨y, y1, y2, -⟩ := hval x
    have g2 : |lin (v m) x| ≤ M := by
      rw [y1]; have : |y| ≤ (M : ℤ) := y2.trans (by exact_mod_cast c4)
      exact_mod_cast this
    have g3 := flip_loss_two (K := lin (L.kr m) x) hl' y1 g2 (lin_hat (b m) x) hβ0 (hβ.trans hη1)
    rw [← lin_add] at g3
    have g4 : √(dot (b m) (b m)) * (6 * (3 + 2 * (M : ℝ) ^ 2)) * (exp |lin (hat (b m)) x| / (1 + lin (L.kr m) x ^ 2))
        ≤ η * (6 * (3 + 2 * (M : ℝ) ^ 2)) * (exp |lin (hat (b m)) x| / (1 + lin (L.kr m) x ^ 2)) := by gcongr
    linarith
  have hfirst := Ex_mono hloss
  rw [Ex_sub, Ex_mul_left, Ex_mul_left] at hfirst
  set Q := Ex fun x => exp |lin (hat (b m)) x| / (1 + lin (L.kr m) x ^ 2) with hQ
  have hQ0 : 0 ≤ Q := Ex_nonneg fun x => by positivity
  have hQ1 : Q ≤ Cs / √(L.N m) := by
    rw [le_div_iff₀ hs, mul_comm]; exact h2 (hat (b m)) (hat_self_le _)
  have t1 := sq_loss (E := E0 * η) hN hfirst (Ex_nonneg fun x => abs_nonneg _) (by positivity) (by
    calc _ ≤ 2 * (η * (6 * (3 + 2 * (M : ℝ) ^ 2)) * (Cs / √(L.N m))) := by gcongr
      _ = _ := by rw [hE0]; ring) hl (by
    have := Ex_cs (fun _ : Cube (n m) => (1 : ℝ)) fun x => |lin (L.kr m + v m) x|
    simp only [one_mul, one_pow, Ex_const, sq_abs] at this
    refine this.trans (le_of_eq ?_)
    rw [← Ex_lin_mul]; exact Ex_congr fun x => sq _)
  -- the second term
  have t2 := sq_from_root hN (c := k0 * (1 / 5 - 3 * η / 20)) (mul_nonneg hk.le (by linarith [hη.2])) (le_trans (le_of_eq (by ring)) h4)
  have hB2 := W_ge2 (L.kr m + v m + b m) (L.kr m + v m) (b m) (by rw [dot_comm]; exact c5)
  rw [hat_weight hb] at hB2
  have t3 : k0 ^ 2 * (1 / 25 - η) ≤ (k0 * (1 / 5 - 3 * η / 20)) ^ 2 := by
    rw [mul_pow]; gcongr; nlinarith
  have t4 := div_le_div_of_nonneg_right t3 hN.le
  refine le_trans ?_ hB2
  refine le_trans ?_ (add_le_add (h1.trans_eq rfl |> fun h => (sub_le_sub_right h _).trans t1) (t4.trans t2))
  have hk2 : 0 < k0 ^ 2 := by positivity
  refine le_of_eq ?_
  field_simp
  ring

end Halfspace
