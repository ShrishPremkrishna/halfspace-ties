import Half.Conc

/-! # The first moment of the integer form -/

namespace Halfspace

open Real Filter Topology MeasureTheory Finset

lemma one_sub_gauss_scaled {N : ℝ} (hN : 0 < N) : IntegrableOn (fun u : ℝ => (1 - exp (-(N / 2) * u ^ 2)) / u ^ 2) (Set.Ioi 0) ∧
    ∫ u in Set.Ioi (0 : ℝ), (1 - exp (-(N / 2) * u ^ 2)) / u ^ 2 = √N * √(π / 2) := by
  have hs := sqrt_pos.2 hN
  have hss := sq_sqrt hN.le
  have e : ∀ u : ℝ, (1 - exp (-(N / 2) * u ^ 2)) / u ^ 2 = N * ((1 - exp (-(u * √N) ^ 2 / 2)) / (u * √N) ^ 2) := fun u => by
    rw [mul_pow, hss, show -(u ^ 2 * N) / 2 = -(N / 2) * u ^ 2 by ring]
    rcases eq_or_ne u 0 with h | h
    · simp [h]
    · field_simp
  simp only [e]
  have h1 := integral_comp_mul_right_Ioi (fun t => (1 - exp (-t ^ 2 / 2)) / t ^ 2) 0 hs
  have h2 := (integrableOn_Ioi_comp_mul_right_iff (fun t => (1 - exp (-t ^ 2 / 2)) / t ^ 2) 0 hs).2 (by rw [zero_mul]; exact one_sub_gauss_integrable)
  refine ⟨h2.const_mul N, ?_⟩
  rw [integral_const_mul, h1, zero_mul, one_sub_gauss_int, smul_eq_mul]
  nth_rw 1 [← mul_self_sqrt hN.le]
  field_simp

lemma int_inv_sq {c : ℝ} (hc : 0 < c) : IntegrableOn (fun u : ℝ => 1 / u ^ 2) (Set.Ioi c) ∧ ∫ u in Set.Ioi c, 1 / u ^ 2 = 1 / c := by
  have h1 := integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) hc
  have h2 := integral_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) hc
  have e : ∀ u ∈ Set.Ioi c, u ^ (-2 : ℝ) = 1 / u ^ 2 := fun u (hu : c < u) => by
    rw [rpow_neg (hc.trans hu).le, one_div]; norm_cast
  refine ⟨h1.congr_fun e measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi e, h2, show (-2 : ℝ) + 1 = -1 by norm_num, rpow_neg_one]; ring

lemma one_sub_psi_int {n : ℕ} (k : Fin n → ℝ) : IntegrableOn (fun u => (1 - psi k u) / u ^ 2) (Set.Ioi 0) := by
  have := (integral_Ex_on _ fun x => one_sub_cos_integrable (lin k x)).1
  refine this.congr_fun (fun u _ => ?_) measurableSet_Ioi
  simp only
  rw [Ex_div, Ex_sub, Ex_const, ← psi_eq]
  simp only [mul_comm]

lemma far_int {n : ℕ} (k : Fin n → ℝ) (c : ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IntegrableOn (fun u => exp (-c * D k u ^ 2) / u ^ 2) (Set.Ioc a b) := by
  have h : ContinuousOn (fun u => exp (-c * D k u ^ 2) / u ^ 2) (Set.Icc a b) :=
    (exp_D_cont k c).continuousOn.div (continuous_pow 2).continuousOn fun u hu => pow_ne_zero 2 (ha.trans_le hu.1).ne'
  exact h.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

lemma gauss_part {N : ℝ} (hN : 0 < N) :
    √N * √(π / 2) - 2 / π ≤ ∫ u in Set.Ioc 0 (π / 2), (1 - exp (-(N / 2) * u ^ 2)) / u ^ 2 := by
  obtain ⟨g1, g2⟩ := one_sub_gauss_scaled hN
  have h2 : (0 : ℝ) < π / 2 := by positivity
  obtain ⟨j1, j2⟩ := int_inv_sq h2
  have i1 := g1.mono_set (Set.Ioi_subset_Ioi h2.le)
  have e := setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (g1.mono_set (fun u (hu : u ∈ Set.Ioc 0 (π / 2)) => hu.1)) i1
  rw [Set.Ioc_union_Ioi_eq_Ioi h2.le, g2] at e
  have h3 : ∫ u in Set.Ioi (π / 2), (1 - exp (-(N / 2) * u ^ 2)) / u ^ 2 ≤ 2 / π := by
    rw [show 2 / π = 1 / (π / 2) by field_simp, ← j2]
    refine setIntegral_mono_on i1 j1 measurableSet_Ioi fun u hu => ?_
    gcongr; linarith [exp_pos (-(N / 2) * u ^ 2)]
  linarith

lemma diff_int {n : ℕ} (k : Fin n → ℝ) {N : ℝ} (hN : 0 < N) :
    IntegrableOn (fun u => (exp (-(N / 2) * u ^ 2) - psi k u) / u ^ 2) (Set.Ioi 0) :=
  ((one_sub_psi_int k).sub (one_sub_gauss_scaled hN).1).congr_fun (fun u _ => by simp only [Pi.sub_apply]; ring) measurableSet_Ioi

lemma far_part {n : ℕ} (k : Fin n → ℝ) {N a : ℝ} (hN : 0 < N) (ha : 0 < a) (b : ℝ) :
    -∫ u in Set.Ioc a b, exp (-(1 / 2) * D k u ^ 2) / u ^ 2 ≤ ∫ u in Set.Ioc a b, (exp (-(N / 2) * u ^ 2) - psi k u) / u ^ 2 := by
  rw [← integral_neg]
  refine setIntegral_mono_on (far_int k (1 / 2) ha b).neg ((diff_int k hN).mono_set fun u hu => ha.trans hu.1) measurableSet_Ioc fun u _ => ?_
  rw [← neg_div]
  gcongr
  have := (abs_le.1 (psi_le k u)).2
  linarith [exp_pos (-(N / 2) * u ^ 2)]

lemma near_part {n : ℕ} (k : Fin n → ℝ) {N S4 q : ℝ} (h2 : ∑ i, k i ^ 2 = N) (h4 : ∑ i, k i ^ 4 = S4) (hN : 0 < N) (hq : 0 < q)
    (hk : ∀ i, |k i| ≤ q) :
    √(π / 2) * (S4 / N / 12) - S4 / N * √(π / 2) / 4 * (q ^ 2 / N) - (S4 / N) ^ 2 * 15 * √(π / 2) / 288 / N
      ≤ √N * ∫ u in Set.Ioc 0 (1 / q), (exp (-(N / 2) * u ^ 2) - psi k u) / u ^ 2 := by
  have hs := sqrt_pos.2 hN
  have hS0 : 0 ≤ S4 := by rw [← h4]; positivity
  have ha0 : 0 < 1 / q := by positivity
  have hsa : Set.Ioc 0 (1 / q) ⊆ Set.Ioi 0 := fun u hu => hu.1
  have i2 := gm_int hN 2
  have i6 := gm_int hN 6
  have j2 := (i2.mono_set hsa).const_mul (S4 / 12)
  have j6 := (i6.mono_set hsa).const_mul (S4 ^ 2 / 288)
  have A5 : S4 / 12 * (∫ u in Set.Ioc 0 (1 / q), u ^ 2 * exp (-(N / 2) * u ^ 2)) - S4 ^ 2 / 288 * (∫ u in Set.Ioc 0 (1 / q), u ^ 6 * exp (-(N / 2) * u ^ 2))
      ≤ ∫ u in Set.Ioc 0 (1 / q), (exp (-(N / 2) * u ^ 2) - psi k u) / u ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub j2 j6]
    refine setIntegral_mono_on (j2.sub j6) ((diff_int k hN).mono_set hsa) measurableSet_Ioc fun u hu => ?_
    have hu0 := hu.1
    have hu1 : ∀ i, |u * k i| ≤ 1 := fun i => by
      rw [abs_mul, abs_of_pos hu0]
      calc _ ≤ 1 / q * q := mul_le_mul hu.2 (hk i) (abs_nonneg _) ha0.le
        _ = 1 := by field_simp
    have h8 := near_diff_ge k h2 h4 hu1
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) h8
    ring
  have A6 : ∫ u in Set.Ioc 0 (1 / q), u ^ 6 * exp (-(N / 2) * u ^ 2) ≤ ∫ u in Set.Ioi 0, u ^ 6 * exp (-(N / 2) * u ^ 2) := by
    refine setIntegral_mono_set i6 ?_ (Eventually.of_forall hsa)
    exact Eventually.of_forall fun u => by simp only [Pi.zero_apply]; positivity
  have A7 : (∫ u in Set.Ioi 0, u ^ 2 * exp (-(N / 2) * u ^ 2)) - q ^ 2 * (∫ u in Set.Ioi 0, u ^ 4 * exp (-(N / 2) * u ^ 2))
      ≤ ∫ u in Set.Ioc 0 (1 / q), u ^ 2 * exp (-(N / 2) * u ^ 2) := by
    have e := setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (i2.mono_set hsa) (i2.mono_set (Set.Ioi_subset_Ioi ha0.le))
    rw [Set.Ioc_union_Ioi_eq_Ioi ha0.le] at e
    have h9 := gm_tail hN ha0 2
    rw [show 1 / (1 / q) ^ 2 = q ^ 2 by field_simp] at h9
    linarith
  have m2 := gm2 hN
  have m4 := gm4 hN
  have m6 := gm6 hN
  have B1 := (sub_le_sub (mul_le_mul_of_nonneg_left A7 (show 0 ≤ S4 / 12 by positivity))
    (mul_le_mul_of_nonneg_left A6 (show 0 ≤ S4 ^ 2 / 288 by positivity))).trans A5
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left B1 hs.le)
  set I2 := ∫ u in Set.Ioi (0 : ℝ), u ^ 2 * exp (-(N / 2) * u ^ 2)
  set I4 := ∫ u in Set.Ioi (0 : ℝ), u ^ 4 * exp (-(N / 2) * u ^ 2)
  set I6 := ∫ u in Set.Ioi (0 : ℝ), u ^ 6 * exp (-(N / 2) * u ^ 2)
  calc _ = S4 / 12 * (√(π / 2) / N) - S4 / 12 * q ^ 2 * (3 * √(π / 2) / N ^ 2) - S4 ^ 2 / 288 * (15 * √(π / 2) / N ^ 3) := by field_simp; ring
    _ = S4 / 12 * (√N * I2) - S4 / 12 * q ^ 2 * (√N * I4) - S4 ^ 2 / 288 * (√N * I6) := by rw [m2, m4, m6]
    _ = _ := by ring

variable {n : ℕ → ℕ}

/-- The part with `1 / u ^ 2`. -/
lemma Lat.first_part (L : Lat n) : ∀ ε > 0, ∀ᶠ m in atTop,
    √(π / 2) * (L.N m + L.b4 m / 12) - √(L.N m) * (2 / π) - ε ≤ √(L.N m) * ∫ u in Set.Ioc 0 (π / 2), (1 - psi (L.kr m) u) / u ^ 2 := by
  intro ε hε
  have hB := L.B_pos
  have hc0p : 0 < √(π / 2) := sqrt_pos.2 (by positivity)
  filter_upwards [L.far (c := 1 / 2) (by norm_num) (ε / 3) (by positivity), L.N_pos, L.four', L.max_entry,
    (L.root_small (L.B * √(π / 2) / 4)).eventually (ge_mem_nhds (show 0 < ε / 3 by positivity)),
    (L.inv_small (L.B ^ 2 * 15 * √(π / 2) / 288)).eventually (ge_mem_nhds (show 0 < ε / 3 by positivity))]
    with m h1 hN h4 ⟨q, hq0, hq1, hq2, hq3, hq4⟩ h5 h6
  have hs := sqrt_pos.2 hN
  have ha0 : 0 < 1 / q := by positivity
  have ha2 : 1 / q ≤ π / 2 := by
    have : 1 / q ≤ 1 := by rw [div_le_one hq0]; exact hq3
    linarith [pi_gt_three]
  have hd := diff_int (L.kr m) hN
  have hg := (one_sub_gauss_scaled hN).1
  have hI0 : Set.Ioc 0 (π / 2) ⊆ Set.Ioi 0 := fun u hu => hu.1
  have A2 : ∫ u in Set.Ioc 0 (π / 2), (1 - psi (L.kr m) u) / u ^ 2 = (∫ u in Set.Ioc 0 (π / 2), (1 - exp (-(L.N m / 2) * u ^ 2)) / u ^ 2)
      + ∫ u in Set.Ioc 0 (π / 2), (exp (-(L.N m / 2) * u ^ 2) - psi (L.kr m) u) / u ^ 2 := by
    rw [← integral_add (hg.mono_set hI0) (hd.mono_set hI0)]
    exact integral_congr_ae (Eventually.of_forall fun u => by simp only; ring)
  have A3 := setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hd.mono_set fun u (hu : u ∈ Set.Ioc 0 (1 / q)) => hu.1) (hd.mono_set fun u (hu : u ∈ Set.Ioc (1 / q) (π / 2)) => ha0.trans hu.1)
  rw [Set.Ioc_union_Ioc_eq_Ioc ha0.le ha2] at A3
  have h7 := h1 q hq0 hq1 hq2
  rw [integral_Icc_eq_integral_Ioc] at h7
  have A4 := mul_le_mul_of_nonneg_left (far_part (L.kr m) hN ha0 (π / 2)) hs.le
  have A8 := near_part (L.kr m) (N := L.N m) rfl rfl hN hq0 hq1
  have hb : L.b4 m = (∑ i, L.kr m i ^ 4) / L.N m := rfl
  rw [← hb] at A8
  have hbB : L.b4 m ≤ L.B := by rw [hb]; exact (div_le_iff₀ hN).2 h4
  have hb0 : 0 ≤ L.b4 m := by rw [hb]; positivity
  have B4 : L.b4 m * √(π / 2) / 4 * (q ^ 2 / L.N m) ≤ ε / 3 := le_trans (by gcongr) h5
  have B5 : L.b4 m ^ 2 * 15 * √(π / 2) / 288 / L.N m ≤ ε / 3 := le_trans (by gcongr) h6
  have A9 := mul_le_mul_of_nonneg_left (gauss_part hN) hs.le
  rw [mul_sub, ← mul_assoc, mul_self_sqrt hN.le] at A9
  rw [A2, A3, mul_add, mul_add]
  linarith

theorem Lat.first_moment {n : ℕ → ℕ} (L : Lat n) : ∀ ε > 0, ∀ᶠ m in atTop,
    k0 / √(L.N m) * (L.N m + L.b4 m / 12 - (if L.p = 0 then 1 / 3 else -(1 / 6)) - ε) ≤ Ex fun x => |lin (L.kr m) x| := by
  intro ε hε
  set c0 := √(π / 2) with hc0
  have hc0p : 0 < c0 := sqrt_pos.2 (by positivity)
  obtain ⟨c1, c2⟩ := L.conc (fun u => 1 / sin u ^ 2 - 1 / u ^ 2) (1 / 3) 3 (by fun_prop) fun u hu => cosec_bound hu
  obtain ⟨d1, d2⟩ := L.conc (fun u => 1 / (1 + cos u)) (1 / 2) 1 (by fun_prop) fun u hu => cosp_bound hu
  filter_upwards [L.first_part (c0 * ε / 3) (by positivity), c2 (c0 * ε / 3) (by positivity), d2 (c0 * ε / 3) (by positivity), L.N_pos]
    with m h1 h2 h3 hN
  have hs := sqrt_pos.2 hN
  set I := Set.Ioc 0 (π / 2) with hI
  set o : ℝ := if L.p = 0 then 0 else 1 with ho
  have hpz : ((L.p : ℕ) : ℤ) = 0 ↔ L.p = 0 := by rw [Nat.cast_eq_zero, Fin.val_eq_zero_iff]
  have hE := Ex_abs_fold (L.k m) _ (L.par m)
  change Ex (fun x => |lin (L.kr m) x|) = 2 / π * ∫ u in I, (1 - psi (L.kr m) u * gA (L.p : ℕ) u) / sin u ^ 2 at hE
  have ipsi : IntegrableOn (fun u => (1 - psi (L.kr m) u) / u ^ 2) I := (one_sub_psi_int (L.kr m)).mono_set fun u hu => hu.1
  have ih : IntegrableOn (fun u => 1 / sin u ^ 2 - 1 / u ^ 2) I := cosec_integrable
  have e1 : ∫ u in I, (1 - psi (L.kr m) u * gA (L.p : ℕ) u) / sin u ^ 2
      = (∫ u in I, (1 - psi (L.kr m) u) / u ^ 2) + (∫ u in I, (1 / sin u ^ 2 - 1 / u ^ 2))
        - (∫ u in I, psi (L.kr m) u * (1 / sin u ^ 2 - 1 / u ^ 2)) + o * ∫ u in I, psi (L.kr m) u * (1 / (1 + cos u)) := by
    have s1 : IntegrableOn (fun u => (1 - psi (L.kr m) u) / u ^ 2 + (1 / sin u ^ 2 - 1 / u ^ 2)) I := ipsi.add ih
    have s2 : IntegrableOn (fun u => (1 - psi (L.kr m) u) / u ^ 2 + (1 / sin u ^ 2 - 1 / u ^ 2)
      - psi (L.kr m) u * (1 / sin u ^ 2 - 1 / u ^ 2)) I := s1.sub (c1 m)
    rw [← integral_const_mul, ← integral_add ipsi ih, ← integral_sub s1 (c1 m), ← integral_add s2 ((d1 m).const_mul o)]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    have hsin := sin_pos' hu
    have hcos := cos_nonneg' hu
    have hu0 := hu.1
    have hsc := sin_sq_add_cos_sq u
    simp only [gA, hpz, ho]
    split_ifs
    · field_simp; ring
    · have : sin u ^ 2 = (1 - cos u) * (1 + cos u) := by linarith
      have h1c : 1 - cos u ≠ 0 := by
        intro h; rw [h, zero_mul] at this; exact (pow_pos hsin 2).ne' this
      have h2c : 1 + cos u ≠ 0 := by positivity
      rw [this]; field_simp; ring
  have e2 : ∫ u in I, (1 / sin u ^ 2 - 1 / u ^ 2) = 2 / π := by rw [← int_cosec, intervalIntegral.integral_of_le (by positivity)]
  have hk : k0 = 2 / π * c0 := by
    have := gauss_half hN; have h5 := gm0 hN
    rw [hc0, ← h5, this]; ring
  have h4 : c0 * (L.N m + L.b4 m / 12 - (if L.p = 0 then 1 / 3 else -(1 / 6)) - ε)
      ≤ √(L.N m) * ∫ u in I, (1 - psi (L.kr m) u * gA (L.p : ℕ) u) / sin u ^ 2 := by
    rw [e1, e2]
    have h2' := (abs_le.1 h2).2
    have h3' := (abs_le.1 h3).1
    simp only [ho]
    split_ifs <;> nlinarith
  rw [hE, div_mul_eq_mul_div, div_le_iff₀ hs, hk, mul_assoc, mul_assoc, mul_comm _ (√(L.N m))]
  gcongr

end Halfspace
