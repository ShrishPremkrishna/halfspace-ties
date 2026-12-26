import Half.CaseA
import Half.Lattice

/-! # There is at most one resonance -/

namespace Halfspace

open Real Filter Finset Topology

/-- A sequence of unit vectors, with bounds `δ m → 0` for the entries. -/
structure Seq (n : ℕ → ℕ) where
  /-- the vectors -/
  a : ∀ m, Fin (n m) → ℝ
  /-- the bounds -/
  δ : ℕ → ℝ
  unit : ∀ m, ∑ i, a m i ^ 2 = 1
  pos : ∀ m, 0 < δ m
  le : ∀ m i, |a m i| ≤ δ m
  zero : Tendsto δ atTop (𝓝 0)

variable {n : ℕ → ℕ}

/-- The sum of the fourth powers. -/
def Seq.β (s : Seq n) (m : ℕ) : ℝ := ∑ i, s.a m i ^ 4

/-- A subsequence. -/
def Seq.comp (s : Seq n) (φ : ℕ → ℕ) (hφ : StrictMono φ) : Seq (fun m => n (φ m)) where
  a m := s.a (φ m)
  δ m := s.δ (φ m)
  unit m := s.unit (φ m)
  pos m := s.pos (φ m)
  le m := s.le (φ m)
  zero := s.zero.comp hφ.tendsto_atTop

theorem Seq.β_nonneg (s : Seq n) (m : ℕ) : 0 ≤ s.β m := sum_nonneg fun i _ => by positivity

theorem Seq.top (s : Seq n) (c : ℝ) : ∀ᶠ m in atTop, c ≤ 1 / s.δ m := by
  have h := s.zero.eventually_le_const (show (0 : ℝ) < 1 / (|c| + 1) by positivity)
  filter_upwards [h] with m hm
  rw [le_div_iff₀ (by positivity)] at hm
  rw [le_div_iff₀ (s.pos m)]
  nlinarith [le_abs_self c, s.pos m]

/-- A time with bounded `D` that is not bounded itself lies beyond `1 / √β`. -/
theorem Seq.far (s : Seq n) (R : ℝ) : ∀ᶠ m in atTop, ∀ t, D (s.a m) t ≤ R → R < t → 1 / s.δ m ≤ t ∧ 1 ≤ √(s.β m) * t := by
  filter_upwards [s.top (2 * |R| + 1)] with m hm t h1 h2
  have h3 := (zero_le_D _ _).trans h1
  rw [abs_of_nonneg h3] at hm
  have t0 : 0 < t := h3.trans_lt h2
  have h4 : 1 / s.δ m ≤ t := by
    by_contra hc
    push Not at hc
    rw [D_small _ (s.unit m) fun i => ?_, abs_of_pos t0] at h1
    · linarith
    · rw [abs_mul, abs_of_pos t0]
      have h5 : t * s.δ m ≤ 1 := ((lt_div_iff₀ (s.pos m)).1 hc).le
      have h6 := mul_le_mul_of_nonneg_left (s.le m i) t0.le
      linarith [pi_gt_three]
  refine ⟨h4, ?_⟩
  have h5 := first_resonance (s.a m) (s.unit m) (s.le m) h4 (R := R) (by
    have h6 := s.pos m
    rw [le_div_iff₀ h6] at hm; nlinarith) h1
  rw [mul_comm]
  have h7 : (t * √(s.β m)) ^ 2 = t ^ 2 * s.β m := by rw [mul_pow, sq_sqrt (s.β_nonneg m)]
  have h8 : 1 ≤ (t * √(s.β m)) ^ 2 := by rw [h7]; exact h5
  exact (one_le_sq_iff₀ (by positivity)).1 h8

/-- The time `t m` separates: up to it, `D` is bounded only near `0` and near `t m`. -/
def Seq.Sep (s : Seq n) (t : ℕ → ℝ) : Prop :=
  ∀ R : ℝ, ∃ C : ℝ, ∀ᶠ m in atTop, ∀ u, 0 ≤ u → u ≤ t m → D (s.a m) u ≤ R → u ≤ C ∨ t m - u ≤ C

/-- Going down to a separating time, by induction on the bound for `√β t`. -/
theorem Seq.exists_sep (M : ℕ) : ∀ (n : ℕ → ℕ) (s : Seq n) (t : ℕ → ℝ) (R : ℝ), (∀ m, D (s.a m) (t m) ≤ R) →
    (∀ m, 1 / s.δ m ≤ t m) → (∀ m, √(s.β m) * t m ≤ M) →
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (t' : ℕ → ℝ) (R' : ℝ), (∀ m, D (s.a (φ m)) (t' m) ≤ R') ∧ (∀ m, 1 / s.δ (φ m) ≤ t' m) ∧
      (∀ m, √(s.β (φ m)) * t' m ≤ M) ∧ (s.comp φ hφ).Sep t' := by
  induction M with
  | zero =>
    intro n s t R h1 h2 h3
    obtain ⟨m, h4, h5⟩ := ((s.far R).and (s.top (R + 1))).exists
    have := (h4 (t m) (h1 m) (by linarith [h2 m])).2
    have h6 := h3 m
    norm_num at h6; linarith
  | succ M ih =>
    intro n s t R h1 h2 h3
    by_cases hs : s.Sep t
    · exact ⟨id, strictMono_id, t, R, h1, h2, h3, hs⟩
    unfold Seq.Sep at hs
    push Not at hs
    obtain ⟨R1, hR1⟩ := hs
    have key : ∀ j : ℕ, ∃ᶠ m in atTop, (∃ u, D (s.a m) u ≤ R + |R1| ∧ 1 / s.δ m ≤ u ∧ √(s.β m) * u ≤ M) := by
      intro j
      refine ((hR1 (R + |R1|)).and_eventually (s.far (R + |R1|))).mono ?_
      rintro m ⟨⟨u, u0, u1, u2, u3, u4⟩, hf⟩
      have R0 : 0 ≤ R := (zero_le_D _ _).trans (h1 m)
      have h5 := hf u (by linarith [le_abs_self R1]) u3
      have h6 := hf (t m - u) ((D_sub_le _ _ _).trans (add_le_add (h1 m) (u2.trans (le_abs_self _)))) u4
      refine ⟨u, by linarith [le_abs_self R1], h5.1, ?_⟩
      have h7 := h3 m
      push_cast at h7
      have h8 : √(s.β m) * (t m - u) = √(s.β m) * t m - √(s.β m) * u := by ring
      linarith [h6.2]
    obtain ⟨φ, hφ, h4⟩ := extraction_of_frequently_atTop (key 0)
    choose t' g1 g2 g3 using h4
    obtain ⟨ψ, hψ, t'', R', k1, k2, k3, k4⟩ := ih _ (s.comp φ hφ) t' _ g1 g2 g3
    refine ⟨φ ∘ ψ, hφ.comp hψ, t'', R', k1, k2, fun m => (k3 m).trans (by push_cast; linarith), k4⟩

/-- Moving `t` to a minimum of the distance to the lattice near it. -/
theorem exists_min {n : ℕ} (a : Fin n → ℝ) {t δ R : ℝ} (ha : ∑ i, a i ^ 2 = 1) (hd : ∀ i, |a i| ≤ δ) (hδ : 0 < δ)
    (ht : D a t ≤ R) (hR : 2 * R + 1 ≤ 1 / δ) :
    ∃ t0, |t0 - t| ≤ 2 * R + 1 ∧ D a t0 ≤ R ∧ dot (fun i => t0 * a i - π * round (t0 * a i / π)) a = 0 := by
  have R0 := (zero_le_D a t).trans ht
  obtain ⟨t0, h0, hmin⟩ := isCompact_Icc.exists_isMinOn (s := Set.Icc (t - (2 * R + 1)) (t + (2 * R + 1))) ⟨t, by constructor <;> linarith⟩
    (continuous_D a).continuousOn
  have hD : D a t0 ≤ R := (hmin (by constructor <;> linarith : t ∈ Set.Icc (t - (2 * R + 1)) (t + (2 * R + 1)))).trans ht
  -- the minimum is inside
  have hin : t0 ∈ Set.Ioo (t - (2 * R + 1)) (t + (2 * R + 1)) := by
    have h1 : |t0 - t| ≤ 2 * R + 1 := abs_le.2 ⟨by linarith [h0.1], by linarith [h0.2]⟩
    have h2 : D a (t0 - t) = |t0 - t| := D_small a ha fun i => by
      rw [abs_mul]
      have h3 : |t0 - t| * |a i| ≤ 1 / δ * δ := mul_le_mul (h1.trans hR) (hd i) (abs_nonneg _) (by positivity)
      have h4 : 1 / δ * δ = 1 := by field_simp
      linarith [pi_gt_three]
    have h3 : |t0 - t| ≤ 2 * R := by rw [← h2]; linarith [D_sub_le a t0 t]
    obtain ⟨h4, h5⟩ := abs_le.1 h3
    constructor <;> linarith
  refine ⟨t0, abs_le.2 ⟨by linarith [h0.1], by linarith [h0.2]⟩, hD, ?_⟩
  set k : Fin n → ℝ := fun i => π * round (t0 * a i / π) with hk
  set F : ℝ → ℝ := fun s => ∑ i, (s * a i - k i) ^ 2 with hF
  have hF0 : F t0 = D a t0 ^ 2 := by rw [D_sq_eq]; exact sum_congr rfl fun i _ => by rw [dpi, sq_abs]
  have hF1 : ∀ s, D a s ^ 2 ≤ F s := fun s => by
    rw [D_sq_eq]; refine sum_le_sum fun i _ => ?_
    rw [← sq_abs (s * a i - k i)]; exact pow_le_pow_left₀ (dpi_nonneg _) (dpi_le_int _ _) 2
  have hloc : IsLocalMin F t0 := by
    filter_upwards [Ioo_mem_nhds hin.1 hin.2] with s hs
    rw [hF0]; exact (pow_le_pow_left₀ (zero_le_D _ _) (hmin (Set.Ioo_subset_Icc_self hs)) 2).trans (hF1 s)
  have hder : HasDerivAt F (∑ i, 2 * ((t0 * a i - k i) * a i)) t0 := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h1 : HasDerivAt (fun s => s * a i - k i) (a i) t0 := by simpa using ((hasDerivAt_id t0).mul_const (a i)).sub_const (k i)
    exact (h1.pow 2).congr_deriv (by push_cast; ring)
  have := hloc.hasDerivAt_eq_zero hder
  rw [← mul_sum] at this
  have h2 : ∑ i, (t0 * a i - k i) * a i = 0 := by linarith
  exact h2

/-- What the rounding at the time `t0` gives, for one vector. -/
theorem round_facts {n : ℕ} (a : Fin n → ℝ) {t0 R M : ℝ} (ha : ∑ i, a i ^ 2 = 1) (h0 : 1 ≤ t0) (hD : D a t0 ≤ R)
    (hM : √(∑ i, a i ^ 4) * t0 ≤ M) (ho : dot (fun i => t0 * a i - π * round (t0 * a i / π)) a = 0)
    (k : Fin n → ℝ) (hk : k = fun i => (round (t0 * a i / π) : ℝ)) (w : Fin n → ℝ) (hw : w = (t0 / π) • a - k) :
    dot w w ≤ R ^ 2 ∧ (∀ i, |w i| ≤ 1 / 2) ∧ dot w (k + w) = 0 ∧ a = (π / t0) • (k + w) ∧ (∑ i, a i ^ 4) * dot k k ≤ M ^ 2 + R ^ 2 ∧
      (t0 / π) ^ 2 ≤ dot k k ∧ dot k k ≤ (t0 / π) ^ 2 + R ^ 2 ∧ ∑ i, k i ^ 4 ≤ 16 * M ^ 2 * dot k k := by
  have p0 := pi_pos
  have t0' : 0 < t0 := by linarith
  have ez : k + w = (t0 / π) • a := by rw [hw]; abel
  have wi : ∀ i, w i = (1 / π) * (t0 * a i - π * round (t0 * a i / π)) := fun i => by
    rw [hw, hk]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp
  have w1 : dot w w = D a t0 ^ 2 / π ^ 2 := by
    rw [D_sq_eq, sum_div, dot_self_eq]; refine sum_congr rfl fun i _ => ?_
    rw [wi, mul_pow, dpi, sq_abs]; ring
  have R0 := (zero_le_D a t0).trans hD
  have hw2 : dot w w ≤ R ^ 2 := by
    rw [w1, div_le_iff₀ (by positivity)]
    have h1 := pow_le_pow_left₀ (zero_le_D a t0) hD 2
    have h2 : 1 ≤ π ^ 2 := by nlinarith [pi_gt_three]
    exact h1.trans (le_mul_of_one_le_right (sq_nonneg _) h2)
  have hwz : dot w (k + w) = 0 := by
    have : w = (1 / π) • fun i => t0 * a i - π * round (t0 * a i / π) := by funext i; rw [wi]; rfl
    rw [ez, dot_smul_right, this, dot_smul_left, ho]; ring
  have hwi : ∀ i, |w i| ≤ 1 / 2 := fun i => by
    have : w i = t0 * a i / π - round (t0 * a i / π) := by rw [wi]; field_simp
    rw [this]; exact abs_sub_round _
  have hN : dot k k = (t0 / π) ^ 2 + dot w w := by
    have e : k = (k + w) - w := by abel
    have h1 : dot k k = dot (k + w) (k + w) - 2 * dot (k + w) w + dot w w := by
      conv_lhs => rw [e]
      exact dot_sub_self _ _
    rw [h1, dot_comm (k + w) w, hwz, ez, dot_smul_left, dot_smul_right, dot_self_eq a, ha]; ring
  have β0 : 0 ≤ ∑ i, a i ^ 4 := sum_nonneg fun i _ => by positivity
  have β1 : ∑ i, a i ^ 4 ≤ 1 := by
    calc _ ≤ ∑ i, a i ^ 2 := sum_le_sum fun i _ => by
          have h1 : a i ^ 2 ≤ 1 := by rw [← ha, ← dot_self_eq]; exact sq_le_dot a i
          nlinarith [sq_nonneg (a i)]
      _ = 1 := ha
  have hM2 : (∑ i, a i ^ 4) * t0 ^ 2 ≤ M ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hM 2
    rwa [mul_pow, sq_sqrt β0] at this
  have hπ : (t0 / π) ^ 2 ≤ t0 ^ 2 := by
    rw [div_pow]; exact div_le_self (sq_nonneg _) (by nlinarith [pi_gt_three])
  have hN1 : (t0 / π) ^ 2 ≤ dot k k := by rw [hN]; linarith [dot_self_nonneg w]
  refine ⟨hw2, hwi, hwz, ?_, ?_, hN1, by rw [hN]; linarith, ?_⟩
  · rw [ez, smul_smul, show π / t0 * (t0 / π) = 1 by field_simp, one_smul]
  · rw [hN, mul_add]
    have h1 := mul_le_mul_of_nonneg_left hπ β0
    have h2 : (∑ i, a i ^ 4) * dot w w ≤ 1 * R ^ 2 := mul_le_mul β1 hw2 (dot_self_nonneg w) zero_le_one
    linarith
  · have h1 : ∀ i, k i ^ 4 ≤ 16 * ((t0 / π) * a i) ^ 4 := fun i => by
      have h2 : |k i| ≤ 2 * |(t0 / π) * a i| := by
        have e : (t0 / π) * a i = k i + w i := by have := congrFun ez i; simpa using this.symm
        rw [e]
        rcases eq_or_ne (round (t0 * a i / π)) 0 with h | h
        · have : k i = 0 := by rw [hk]; simp [h]
          rw [this, abs_zero]; positivity
        · have h3 : 1 ≤ |k i| := by simp only [hk]; exact_mod_cast Int.one_le_abs h
          have h4 := abs_sub_abs_le_abs_sub (k i) (-w i)
          rw [abs_neg, sub_neg_eq_add] at h4
          linarith [hwi i]
      have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 4
      rw [mul_pow, ← abs_pow, ← abs_pow, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at h3
      linarith
    calc _ ≤ ∑ i, 16 * ((t0 / π) * a i) ^ 4 := sum_le_sum fun i _ => h1 i
      _ = 16 * ((t0 / π) ^ 2 * (∑ i, a i ^ 4)) * (t0 / π) ^ 2 := by
          simp only [mul_pow, mul_sum, sum_mul]; exact sum_congr rfl fun i _ => by ring
      _ ≤ 16 * M ^ 2 * dot k k := by
          refine mul_le_mul ?_ hN1 (sq_nonneg _) (by positivity)
          have := mul_le_mul_of_nonneg_right hπ β0
          linarith

/-- The integer vectors at the separating time have one resonance. -/
theorem lattice_of_sep (s : Seq n) (t : ℕ → ℝ) (R M : ℝ) (h1 : ∀ m, D (s.a m) (t m) ≤ R) (h2 : ∀ m, 1 / s.δ m ≤ t m)
    (h3 : ∀ m, √(s.β m) * t m ≤ M) (hs : s.Sep t) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (L : Lat (fun m => n (φ m))) (w : ∀ m, Fin (n (φ m)) → ℝ) (ρ : ℕ → ℝ) (S C : ℝ), ∀ m,
      0 < ρ m ∧ dot (w m) (w m) ≤ S ∧ (∀ i, |w m i| ≤ 1 / 2) ∧ dot (w m) (L.kr m + w m) = 0 ∧
      s.a (φ m) = ρ m • (L.kr m + w m) ∧ (∑ i, s.a (φ m) i ^ 4) * L.N m ≤ C := by
  have R0 : 0 ≤ R := (zero_le_D _ _).trans (h1 0)
  have p0 := pi_pos
  have good : ∀ᶠ m in atTop, ∃ t0 : ℝ, |t0 - t m| ≤ 2 * R + 1 ∧ D (s.a m) t0 ≤ R ∧ 1 ≤ t0 ∧ √(s.β m) * t0 ≤ M + (2 * R + 1) ∧
      dot (fun i => t0 * s.a m i - π * round (t0 * s.a m i / π)) (s.a m) = 0 := by
    filter_upwards [s.top (2 * R + 2)] with m hm
    obtain ⟨t0, g1, g2, g3⟩ := exists_min (s.a m) (s.unit m) (s.le m) (s.pos m) (h1 m) (by linarith)
    obtain ⟨g4, g5⟩ := abs_le.1 g1
    refine ⟨t0, g1, g2, by linarith [h2 m], ?_, g3⟩
    have b1 : √(s.β m) ≤ 1 := by
      refine sqrt_le_one.2 ?_
      calc _ ≤ ∑ i, s.a m i ^ 2 := sum_le_sum fun i _ => by
            have h1 : s.a m i ^ 2 ≤ 1 := by rw [← s.unit m, ← dot_self_eq]; exact sq_le_dot _ i
            nlinarith [sq_nonneg (s.a m i)]
        _ = 1 := s.unit m
    nlinarith [h3 m, sqrt_nonneg (s.β m)]
  have par : ∃ p : Fin 2, ∃ᶠ m in atTop, ∃ t0 : ℝ, (|t0 - t m| ≤ 2 * R + 1 ∧ D (s.a m) t0 ≤ R ∧ 1 ≤ t0 ∧ √(s.β m) * t0 ≤ M + (2 * R + 1) ∧
      dot (fun i => t0 * s.a m i - π * round (t0 * s.a m i / π)) (s.a m) = 0) ∧
      (∑ i, round (t0 * s.a m i / π)) % 2 = ((p : ℕ) : ℤ) := by
    have h : ∃ᶠ m in atTop, _ := good.frequently
    have h' := h.mono (q := fun m => (∃ t0 : ℝ, (|t0 - t m| ≤ 2 * R + 1 ∧ D (s.a m) t0 ≤ R ∧ 1 ≤ t0 ∧ √(s.β m) * t0 ≤ M + (2 * R + 1) ∧
        dot (fun i => t0 * s.a m i - π * round (t0 * s.a m i / π)) (s.a m) = 0) ∧
        (∑ i, round (t0 * s.a m i / π)) % 2 = (((0 : Fin 2) : ℕ) : ℤ)) ∨ (∃ t0 : ℝ, (|t0 - t m| ≤ 2 * R + 1 ∧ D (s.a m) t0 ≤ R ∧ 1 ≤ t0 ∧ √(s.β m) * t0 ≤ M + (2 * R + 1) ∧
        dot (fun i => t0 * s.a m i - π * round (t0 * s.a m i / π)) (s.a m) = 0) ∧
        (∑ i, round (t0 * s.a m i / π)) % 2 = (((1 : Fin 2) : ℕ) : ℤ))) (by
      rintro m ⟨t0, g⟩
      rcases Int.emod_two_eq_zero_or_one (∑ i, round (t0 * s.a m i / π)) with e | e
      · exact Or.inl ⟨t0, g, by simpa using e⟩
      · exact Or.inr ⟨t0, g, by simpa using e⟩)
    rcases frequently_or_distrib.1 h' with g | g
    · exact ⟨0, g⟩
    · exact ⟨1, g⟩
  obtain ⟨p, hp⟩ := par
  obtain ⟨φ, hφ, h4⟩ := extraction_of_frequently_atTop hp
  choose t0 g gp using h4
  let k : ∀ m, Fin (n (φ m)) → ℤ := fun m i => round (t0 m * s.a (φ m) i / π)
  let kr : ∀ m, Fin (n (φ m)) → ℝ := fun m i => (round (t0 m * s.a (φ m) i / π) : ℝ)
  let w : ∀ m, Fin (n (φ m)) → ℝ := fun m => (t0 m / π) • s.a (φ m) - kr m
  have F := fun m => round_facts (s.a (φ m)) (s.unit (φ m)) (g m).2.2.1 (g m).2.1 (g m).2.2.2.1 (g m).2.2.2.2 (kr m) rfl (w m) rfl
  have eN : ∀ m, ∑ i, (k m i : ℝ) ^ 2 = dot (kr m) (kr m) := fun m => (dot_self_eq _).symm
  have ttop : Tendsto t0 atTop atTop := by
    rw [tendsto_atTop]
    intro c
    filter_upwards [hφ.tendsto_atTop.eventually (s.top (c + (2 * R + 1)))] with m hm
    linarith [h2 (φ m), (abs_le.1 (g m).1).1]
  have top' : Tendsto (fun m => ∑ i, (k m i : ℝ) ^ 2) atTop atTop := by
    have h5 : Tendsto (fun m => (t0 m / π) ^ 2) atTop atTop := (tendsto_pow_atTop two_ne_zero).comp (ttop.atTop_div_const p0)
    exact tendsto_atTop_mono (fun m => by rw [eN]; exact (F m).2.2.2.2.2.1) h5
  have sep' : ∀ R1 : ℝ, ∃ C : ℝ, ∀ᶠ m in atTop, ∀ u ∈ Set.Icc 0 π,
      D (kr m) u ≤ R1 → min u (π - u) * √(∑ i, (k m i : ℝ) ^ 2) ≤ C := by
    intro R1
    obtain ⟨C, hC⟩ := hs (R1 + π * R)
    refine ⟨(|C| + (2 * R + 1)) * (1 + π * R), ?_⟩
    filter_upwards [hφ.tendsto_atTop.eventually hC] with m hm u hu hD
    obtain ⟨f1, -, -, -, -, -, f7, -⟩ := F m
    obtain ⟨c1, -, c3, -, -⟩ := g m
    obtain ⟨c4, c5⟩ := abs_le.1 c1
    have T0 : 0 < t0 m := by linarith
    set v := u * (t0 m / π) with hv
    have v0 : 0 ≤ v := mul_nonneg hu.1 (by positivity)
    have d1 : D (s.a (φ m)) v ≤ R1 + π * R := by
      have e : (t0 m / π) • s.a (φ m) = kr m + w m := by simp only [w]; abel
      rw [hv, ← D_smul, e]
      refine (D_add_vec _ _ _).trans (add_le_add hD ?_)
      rw [abs_of_nonneg hu.1]
      exact mul_le_mul hu.2 (sqrt_le_iff.2 ⟨R0, f1⟩) (sqrt_nonneg _) p0.le
    have d2 : min v (t0 m - v) ≤ |C| + (2 * R + 1) := by
      by_cases h5 : v ≤ t (φ m)
      · rcases hm v v0 h5 d1 with h6 | h6
        · exact (min_le_left _ _).trans (by linarith [le_abs_self C])
        · exact (min_le_right _ _).trans (by linarith [le_abs_self C])
      · exact (min_le_right _ _).trans (by push Not at h5; linarith [abs_nonneg C])
    have e1 : min u (π - u) = min v (t0 m - v) * (π / t0 m) := by
      rw [min_mul_of_nonneg _ _ (by positivity), hv]; congr 1 <;> field_simp
    have e2 : √(∑ i, (k m i : ℝ) ^ 2) ≤ t0 m / π + R := by
      rw [eN]; refine sqrt_le_iff.2 ⟨by positivity, f7.trans ?_⟩
      have : 0 ≤ t0 m / π * R := by positivity
      nlinarith
    have m0 : 0 ≤ min u (π - u) := le_min hu.1 (by linarith [hu.2])
    calc _ ≤ min u (π - u) * (t0 m / π + R) := mul_le_mul_of_nonneg_left e2 m0
      _ = min v (t0 m - v) * (1 + π * R / t0 m) := by rw [e1]; field_simp
      _ ≤ (|C| + (2 * R + 1)) * (1 + π * R) := by
          refine mul_le_mul d2 ?_ (by positivity) (by positivity)
          have : π * R / t0 m ≤ π * R := div_le_self (by positivity) c3
          linarith
  let L : Lat (fun m => n (φ m)) := ⟨k, p, 16 * (M + (2 * R + 1)) ^ 2, gp, top',
    Eventually.of_forall fun m => by rw [eN]; exact (F m).2.2.2.2.2.2.2, sep'⟩
  refine ⟨φ, hφ, L, w, fun m => π / t0 m, R ^ 2, (M + (2 * R + 1)) ^ 2 + R ^ 2, fun m => ⟨div_pos p0 (by linarith [(g m).2.2.1]), (F m).1, (F m).2.1, (F m).2.2.1, (F m).2.2.2.1, ?_⟩⟩
  rw [L.N_eq]; exact (F m).2.2.2.2.1

theorem dichotomy (n : ℕ → ℕ) (a : ∀ m, Fin (n m) → ℝ) (h1 : ∀ m, ∑ i, a m i ^ 2 = 1)
    (hs : ∀ ε > 0, ∀ᶠ m in atTop, ∀ i, |a m i| ≤ ε) :
    (∀ ε > 0, ∀ᶠ m in atTop, k0 * (1 + (1 / 12 - ε) * ∑ i, a m i ^ 4) ≤ Ex fun x => |lin (a m) x|) ∨
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (L : Lat (fun m => n (φ m))) (w : ∀ m, Fin (n (φ m)) → ℝ) (ρ : ℕ → ℝ) (S C : ℝ), ∀ m,
      0 < ρ m ∧ dot (w m) (w m) ≤ S ∧ (∀ i, |w m i| ≤ 1 / 2) ∧ dot (w m) (L.kr m + w m) = 0 ∧
      a (φ m) = ρ m • (L.kr m + w m) ∧ (∑ i, a (φ m) i ^ 4) * L.N m ≤ C := by
  choose δ d0 hd he d4 d2 using fun m => exists_max (a m) (h1 m)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hs (ε / 2) (half_pos hε)] with m hm
    obtain ⟨i, hi⟩ := he m
    rw [dist_zero_right, norm_eq_abs, abs_of_pos (d0 m), ← hi]
    linarith [hm i]
  by_cases hA : ∀ R M : ℝ, ∀ᶠ m in atTop, ∀ t, 1 / δ m ≤ t → √(∑ i, a m i ^ 4) * t ≤ M → R ≤ D (a m) t
  · exact Or.inl (case_A n a h1 δ d0 hd d4 d2 hδ hA)
  refine Or.inr ?_
  push Not at hA
  obtain ⟨R, M, hf⟩ := hA
  obtain ⟨φ, hφ, h4⟩ := extraction_of_frequently_atTop hf
  choose t g1 g2 g3 using h4
  let s : Seq n := ⟨a, δ, h1, d0, hd, hδ⟩
  obtain ⟨ψ, hψ, t', R', k1, k2, k3, k4⟩ := Seq.exists_sep ⌈M⌉₊ _ (s.comp φ hφ) t R (fun m => (g3 m).le) g1 fun m => (g2 m).trans (Nat.le_ceil M)
  obtain ⟨χ, hχ, L, w, ρ, S, C, h5⟩ := lattice_of_sep ((s.comp φ hφ).comp ψ hψ) t' R' _ k1 k2 k3 k4
  exact ⟨fun m => φ (ψ (χ m)), hφ.comp (hψ.comp hχ), L, w, ρ, S, C, h5⟩

end Halfspace
