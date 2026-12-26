import Half.Lattice
import Half.CaseI
import Half.CaseII
import Half.Normal

/-! # The cases near a tie -/

namespace Halfspace

open Real Filter Finset Topology

theorem Lat.eventually_N_ge {n : ℕ → ℕ} (L : Lat n) (c : ℝ) : ∀ᶠ m in atTop, c ≤ L.N m := L.N_top.eventually_ge_atTop c

theorem Lat.pair_small {n : ℕ → ℕ} (L : Lat n) : ∀ᶠ m in atTop, ∀ u : Fin (n m) → ℝ, IsPair u → 4 * dot (L.kr m) u ^ 2 ≤ L.N m := by
  filter_upwards [L.entry_small (1 / 4) (by norm_num)] with m hm u hu
  have h := pow_le_pow_left₀ (abs_nonneg _) (hu.abs_dot_le hm) 2
  rw [sq_abs, mul_pow, mul_pow, sq_sqrt (L.N_nonneg m)] at h
  linarith

/-- A bound with the excess `c` follows from one with the excess `(b4 - 1) / 6 + c' - e`, `e ≤ c' - c`. -/
theorem drop_b4 {b c c' e N : ℝ} {X : ℝ} (hb : 1 ≤ b) (hN : 0 < N) (h : c + e ≤ c') (hX : k0 ^ 2 * (1 + ((b - 1) / 6 + c' - e) / N) ≤ X) :
    k0 ^ 2 * (1 + c / N) ≤ X := by
  refine le_trans ?_ hX
  have : c / N ≤ ((b - 1) / 6 + c' - e) / N := div_le_div_of_nonneg_right (by linarith) hN.le
  exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

theorem finish_one (B : ℝ) : ∃ η0 > 0, ∀ η ∈ Set.Ioc (0 : ℝ) η0, ∀ (n : ℕ → ℕ) (L : Lat n), L.B ≤ B → L.p = 0 →
    ∀ w : ∀ m, Fin (n m) → ℝ, (∀ m x, lin (L.kr m + w m) x ≠ 0) → (∃ᶠ m in atTop, CaseI η 0 (w m)) →
    ∃ᶠ m in atTop, k0 ^ 2 * (1 + (1 / 16) / L.N m) ≤ W (L.kr m + w m) := by
  obtain ⟨C, hC⟩ := case_one B
  refine ⟨min (1 / 1000) (1 / (128 * (|C| + 1))), by positivity, ?_⟩
  rintro η ⟨h0, h1⟩ n L hB hp w ht hw
  have h2 := h1.trans (min_le_left _ _)
  have h3 : C * (4 * η) ≤ 1 / 32 := by
    have := h1.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith [le_abs_self C, abs_nonneg C]
  have key : ∃ᶠ m in atTop, ∃ (u b : Fin (n m) → ℝ) (t l : ℝ), 0 < l ∧ L.kr m + w m = l • (L.kr m + t • u + b) ∧
      IsPair u ∧ 0 < t ∧ t ≤ 3 / 5 ∧ dot b (L.kr m) = 0 ∧ dot b u = 0 ∧ dot b b ≤ (4 * η * t) ^ 2 := by
    refine (hw.and_eventually ((L.eventually_N_ge 3).and L.pair_small)).mono ?_
    rintro m ⟨⟨-, u, t, hu, t0, t1, hr⟩, hN, hk⟩
    rw [L.N_eq] at hN
    have hk := hk u hu
    rw [L.N_eq] at hk
    obtain ⟨l, t', b, l0, e, b1, b2, t2, t3, b3⟩ := decomp_one _ u _ hu.dot_self hN hk h0 h2 t0 t1 hr
    refine ⟨u, b, t', l, l0, ?_, hu, t2, t3, b1, b2, b3⟩
    rw [← e]; module
  obtain ⟨φ, hφ, hk⟩ := extraction_of_frequently_atTop key
  choose u b t l l0 e hu t0 t1 b1 b2 b3 using hk
  have := hC (4 * η) ⟨by linarith, by linarith⟩ _ (L.comp φ hφ) hB hp u b t fun m => ⟨hu m, t0 m, t1 m, b1 m, b2 m, b3 m, fun x hx => by
    refine ht (φ m) x ?_
    rw [e, lin_smul, show lin (L.kr (φ m) + t m • u m + b m) x = 0 from hx, mul_zero]⟩
  refine hφ.tendsto_atTop.frequently (Eventually.frequently ?_)
  filter_upwards [this, (L.comp φ hφ).one_le_b4, (L.comp φ hφ).eventually_N_ge 1] with m h5 h6 h7
  rw [e, W_smul _ (l0 m)]
  exact drop_b4 h6 (lt_of_lt_of_le one_pos h7) (by linarith) h5

theorem IsHalf.dot_self {n : ℕ} {A : Finset (Fin n)} {v : Fin n → ℝ} (h : IsHalf A v) : dot v v = (#A : ℝ) / 4 := by
  have : ∀ i, v i * v i = if i ∈ A then 1 / 4 else 0 := fun i => by
    split_ifs with hi
    · rcases h.1 i hi with e | e <;> rw [e] <;> norm_num
    · rw [h.2 i hi, zero_mul]
  simp only [dot, this, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]; ring

theorem finish_two (B : ℝ) (M : ℕ) : ∃ η0 > 0, ∀ η ∈ Set.Ioc (0 : ℝ) η0, ∀ (n : ℕ → ℕ) (L : Lat n), L.B ≤ B →
    ∀ w : ∀ m, Fin (n m) → ℝ, (∀ m x, lin (L.kr m + w m) x ≠ 0) →
    (∃ᶠ m in atTop, ∃ (A : Finset (Fin (n m))) (v : Fin (n m) → ℝ), IsHalf A v ∧ Even A.card ∧ 4 ≤ A.card ∧ A.card ≤ M ∧
      dot (w m - v) (w m - v) ≤ η ^ 2) →
    ∃ᶠ m in atTop, k0 ^ 2 * (1 + (1 / 50) / L.N m) ≤ W (L.kr m + w m) := by
  obtain ⟨C, hC⟩ := case_two B M
  refine ⟨min (1 / 1000) (1 / (100 * (|C| + 1))), by positivity, ?_⟩
  rintro η ⟨h0, h1⟩ n L hB w ht hw
  have h2 := h1.trans (min_le_left _ _)
  have h3 : C * (2 * η) ≤ 1 / 50 := by
    have := h1.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith [le_abs_self C, abs_nonneg C]
  have key : ∃ᶠ m in atTop, ∃ (A : Finset (Fin (n m))) (v b : Fin (n m) → ℝ) (l : ℝ), 0 < l ∧
      L.kr m + w m = l • (L.kr m + v + b) ∧ IsHalf A v ∧ Even A.card ∧ 4 ≤ A.card ∧ A.card ≤ M ∧ dot b (L.kr m + v) = 0 ∧
      dot b b ≤ (2 * η) ^ 2 := by
    refine (hw.and_eventually (L.eventually_N_ge (M + 2))).mono ?_
    rintro m ⟨⟨A, v, hv, hA, hA4, hAM, hr⟩, hN⟩
    rw [L.N_eq] at hN
    have hAM' : (#A : ℝ) ≤ M := by exact_mod_cast hAM
    have hL : 1 ≤ dot (L.kr m + v) (L.kr m + v) := by
      have h := dot_self_nonneg (L.kr m + (2 : ℝ) • v)
      rw [dot_add_self, dot_smul_left, dot_smul_right, dot_smul_right, hv.dot_self] at h
      rw [dot_add_self, hv.dot_self]; linarith
    obtain ⟨l, b, l0, e, b1, b2⟩ := decomp_two _ _ hL h0 (by linarith) hr
    refine ⟨A, v, b, l, l0, ?_, hv, hA, hA4, hAM, b1, b2⟩
    rw [← e]; abel
  obtain ⟨φ, hφ, hk⟩ := extraction_of_frequently_atTop key
  choose A v b l l0 e hv hA hA4 hAM b1 b2 using hk
  have := hC (2 * η) ⟨by linarith, by linarith⟩ _ (L.comp φ hφ) hB A v b fun m => ⟨hv m, hA m, hA4 m, hAM m, b1 m, b2 m, fun x hx => by
    refine ht (φ m) x ?_
    rw [e, lin_smul, show lin (L.kr (φ m) + v m + b m) x = 0 from hx, mul_zero]⟩
  refine hφ.tendsto_atTop.frequently (Eventually.frequently ?_)
  filter_upwards [this, (L.comp φ hφ).one_le_b4, (L.comp φ hφ).eventually_N_ge 1] with m h5 h6 h7
  rw [e, W_smul _ (l0 m)]
  exact drop_b4 h6 (lt_of_lt_of_le one_pos h7) (by linarith) h5

/-- Two halves: one of them is moved to the integer vector; what is left is half a pair. -/
theorem shift_pair {n : ℕ} {A : Finset (Fin n)} {v : Fin n → ℝ} (h : IsHalf A v) (h2 : #A = 2) :
    ∃ (i : Fin n) (s : ℤ) (u : Fin n → ℝ), (s = 1 ∨ s = -1) ∧ IsPair u ∧ v - Pi.single i (s : ℝ) = (1 / 2 : ℝ) • u := by
  obtain ⟨i, j, hij, rfl⟩ := card_eq_two.1 h2
  have hi := h.1 i (by simp)
  have hj := h.1 j (by simp)
  obtain ⟨s, hs, hs'⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ v i = s / 2 := by
    rcases hi with e | e
    · exact ⟨1, by simp, by rw [e]; norm_num⟩
    · exact ⟨-1, by simp, by rw [e]; norm_num⟩
  refine ⟨i, s, fun l => (if l = i then -(s : ℝ) else 0) + (if l = j then 2 * v j else 0), hs, ⟨i, j, -s, 2 * v j, hij, ?_, ?_, rfl⟩, ?_⟩
  · rcases hs with rfl | rfl <;> simp
  · rcases hj with e | e <;> rw [e] <;> norm_num
  · funext l
    by_cases h1 : l = i
    · subst h1; simp [hij, hs']; ring
    by_cases h3 : l = j
    · subst h3; simp [h1]
    · have := h.2 l (by simp [h1, h3]); simp [h1, h3, this]

theorem finish_odd_all (B : ℝ) : ∃ η0 > 0, ∀ η ∈ Set.Ioc (0 : ℝ) η0, ∀ (n : ℕ → ℕ) (L : Lat n), L.B ≤ B → L.p = 1 →
    ∀ w : ∀ m, Fin (n m) → ℝ, (∀ m x, lin (L.kr m + w m) x ≠ 0) →
    ∀ (i : ∀ m, Fin (n m)) (s : ℕ → ℤ) (u : ∀ m, Fin (n m) → ℝ), (∀ m, s m = 1 ∨ s m = -1) → (∀ m, IsPair (u m)) →
    (∀ m, dot (w m - Pi.single (i m) (s m : ℝ) - (1 / 2 : ℝ) • u m) (w m - Pi.single (i m) (s m : ℝ) - (1 / 2 : ℝ) • u m) ≤ η ^ 2) →
    ∃ᶠ m in atTop, k0 ^ 2 * (1 + (1 / 32) / L.N m) ≤ W (L.kr m + w m) := by
  obtain ⟨η0, h0, hη0⟩ := finish_one (16 * B + 1)
  refine ⟨η0 / 2, by positivity, ?_⟩
  rintro η ⟨h1, h2⟩ n L hB hp w ht i s u hs hu hr
  obtain ⟨L', hk', hp', hB', hN'⟩ := L.modify (fun m => L.k m + Pi.single (i m) (s m)) 0 1
    (fun m => by
      refine card_le_one.2 fun l hl l' hl' => ?_
      have h3 : ∀ l ∈ ({l | (L.k m + Pi.single (i m) (s m) : Fin (n m) → ℤ) l ≠ L.k m l} : Finset (Fin (n m))), l = i m := fun l hl => by
        by_contra hc
        exact (mem_filter.1 hl).2 (by simp [hc])
      rw [h3 l hl, h3 l' hl'])
    (fun m l => by
      have h3 : |(Pi.single (i m) (s m) : Fin (n m) → ℤ) l| ≤ 1 := by
        by_cases hl : l = i m
        · subst hl; rcases hs m with e | e <;> simp [e]
        · simp [hl]
      have h4 := abs_add_le (L.k m l) ((Pi.single (i m) (s m) : Fin (n m) → ℤ) l)
      simp only [Pi.add_apply, Nat.cast_one]; omega)
    (fun m => by
      have h3 := L.par m
      rw [hp] at h3
      simp only [Pi.add_apply, sum_add_distrib, sum_pi_single', mem_univ, ite_true]
      rcases hs m with e | e <;> rw [e] <;> simp at h3 ⊢ <;> omega)
  have hkr : ∀ m, L'.kr m = L.kr m + Pi.single (i m) (s m : ℝ) := fun m => by
    funext l
    simp only [Lat.kr, hk', Pi.add_apply]
    by_cases hl : l = i m
    · subst hl; simp
    · simp [hl]
  have e : ∀ m, L'.kr m + (w m - Pi.single (i m) (s m : ℝ)) = L.kr m + w m := fun m => by rw [hkr]; abel
  have hB2 : L'.B ≤ 16 * B + 1 := by rw [hB']; linarith
  have hI : ∀ m, CaseI (2 * η) 0 (w m - Pi.single (i m) (s m : ℝ)) := fun m => by
    refine ⟨rfl, u m, 1 / 2, hu m, by norm_num, by linarith, ?_⟩
    have e2 : (2 * η * (1 / 2)) ^ 2 = η ^ 2 := by ring
    rw [e2]; exact hr m
  have ht2 : ∀ m x, lin (L'.kr m + (w m - Pi.single (i m) (s m : ℝ))) x ≠ 0 := fun m x => by rw [e]; exact ht _ x
  have h4 : 2 * η ∈ Set.Ioc 0 η0 := ⟨by linarith, by linarith⟩
  have h6 := (Eventually.of_forall hI).frequently (f := atTop)
  have h3 := hη0 (2 * η) h4 n L' hB2 hp' _ ht2 h6
  refine (h3.and_eventually ((hN'.eventually_le_const (by norm_num : (1 : ℝ) < 2)).and
    ((L.eventually_N_ge 1).and (L'.eventually_N_ge 1)))).mono ?_
  rintro m ⟨h4, h5, h6, h7⟩
  rw [e] at h4
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) h4
  have h6' : 0 < L.N m := by linarith
  rw [div_le_iff₀ h6'] at h5
  have : 1 / 32 / L.N m ≤ 1 / 16 / L'.N m := by
    rw [div_le_div_iff₀ h6' (by linarith)]; linarith
  exact add_le_add le_rfl this

theorem finish_odd (B : ℝ) : ∃ η0 > 0, ∀ η ∈ Set.Ioc (0 : ℝ) η0, ∀ (n : ℕ → ℕ) (L : Lat n), L.B ≤ B → L.p = 1 →
    ∀ w : ∀ m, Fin (n m) → ℝ, (∀ m x, lin (L.kr m + w m) x ≠ 0) →
    (∃ᶠ m in atTop, ∃ (A : Finset (Fin (n m))) (v : Fin (n m) → ℝ), IsHalf A v ∧ A.card = 2 ∧ dot (w m - v) (w m - v) ≤ η ^ 2) →
    ∃ᶠ m in atTop, k0 ^ 2 * (1 + (1 / 32) / L.N m) ≤ W (L.kr m + w m) := by
  obtain ⟨η0, h0, hη0⟩ := finish_odd_all B
  refine ⟨η0, h0, fun η hη n L hB hp w ht hw => ?_⟩
  have key : ∃ᶠ m in atTop, ∃ (i : Fin (n m)) (s : ℤ) (u : Fin (n m) → ℝ), (s = 1 ∨ s = -1) ∧ IsPair u ∧
      dot (w m - Pi.single i (s : ℝ) - (1 / 2 : ℝ) • u) (w m - Pi.single i (s : ℝ) - (1 / 2 : ℝ) • u) ≤ η ^ 2 := by
    refine hw.mono ?_
    rintro m ⟨A, v, hv, hA, hr⟩
    obtain ⟨i, s, u, hs, hu, e⟩ := shift_pair hv hA
    refine ⟨i, s, u, hs, hu, ?_⟩
    rw [← e, sub_sub_sub_cancel_right]; exact hr
  obtain ⟨φ, hφ, hk⟩ := extraction_of_frequently_atTop key
  choose i s u hs hu hr using hk
  exact hφ.tendsto_atTop.frequently (hη0 η hη _ (L.comp φ hφ) hB hp (fun m => w (φ m)) (fun m => ht (φ m)) i s u hs hu hr)

end Halfspace
