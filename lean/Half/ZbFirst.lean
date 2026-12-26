import Half.ZbBand

/-! # The first absolute moment and concentration at zero -/

namespace Halfspace.Z
open Real Finset Filter MeasureTheory X
variable {n : ℕ} {k : Fin n → ℤ} {p : Fin 2} {d a e q : ℝ}

lemma gauss_four_tail {m q : ℝ} (hm : 0 < m) (hq : 0 < q) :
    ∫ u in Set.Ioi (1 / q), u ^ 2 * exp (-(m / 2) * u ^ 2) ≤
      q ^ 4 * ∫ u in Set.Ioi 0, u ^ 6 * exp (-(m / 2) * u ^ 2) := by
  have hs : Set.Ioi (1 / q) ⊆ Set.Ioi 0 := Set.Ioi_subset_Ioi (by positivity)
  have hi := (gm_int hm 2).mono_set hs
  have hj : IntegrableOn (fun u => q ^ 4 * (u ^ 6 * exp (-(m / 2) * u ^ 2))) (Set.Ioi 0) :=
    (gm_int hm 6).const_mul (q ^ 4)
  rw [← integral_const_mul]
  refine (setIntegral_mono_on hi (hj.mono_set hs) measurableSet_Ioi fun u hu => ?_).trans
    (setIntegral_mono_set hj (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall hs))
  have h1 : 1 ≤ q * u := by rw [mul_comm]; exact (div_le_iff₀ hq).mp (le_of_lt hu)
  refine (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (n := 4) h1)).trans_eq ?_
  ring

lemma near_four {n : ℕ} (k : Fin n → ℝ) {N S4 q : ℝ} (h2 : ∑ i, k i ^ 2 = N) (h4 : ∑ i, k i ^ 4 = S4) (hN : 0 < N) (hq : 0 < q)
    (hk : ∀ i, |k i| ≤ q) :
    √(π / 2) * (S4 / N / 12) - S4 / N * 15 * √(π / 2) / 12 * (q ^ 2 / N) ^ 2 - (S4 / N) ^ 2 * 15 * √(π / 2) / 288 / N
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
  have A7 : (∫ u in Set.Ioi 0, u ^ 2 * exp (-(N / 2) * u ^ 2)) - q ^ 4 * (∫ u in Set.Ioi 0, u ^ 6 * exp (-(N / 2) * u ^ 2))
      ≤ ∫ u in Set.Ioc 0 (1 / q), u ^ 2 * exp (-(N / 2) * u ^ 2) := by
    have e := setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (i2.mono_set hsa) (i2.mono_set (Set.Ioi_subset_Ioi ha0.le))
    rw [Set.Ioc_union_Ioi_eq_Ioi ha0.le] at e
    linarith [gauss_four_tail hN hq]
  have m2 := gm2 hN
  have m6 := gm6 hN
  have B1 := (sub_le_sub (mul_le_mul_of_nonneg_left A7 (show 0 ≤ S4 / 12 by positivity))
    (mul_le_mul_of_nonneg_left A6 (show 0 ≤ S4 ^ 2 / 288 by positivity))).trans A5
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left B1 hs.le)
  set I2 := ∫ u in Set.Ioi (0 : ℝ), u ^ 2 * exp (-(N / 2) * u ^ 2)
  set I6 := ∫ u in Set.Ioi (0 : ℝ), u ^ 6 * exp (-(N / 2) * u ^ 2)
  calc _ = S4 / 12 * (√(π / 2) / N) - S4 / 12 * q ^ 4 * (15 * √(π / 2) / N ^ 3) - S4 ^ 2 / 288 * (15 * √(π / 2) / N ^ 3) := by field_simp
    _ = S4 / 12 * (√N * I2) - S4 / 12 * q ^ 4 * (√N * I6) - S4 ^ 2 / 288 * (√N * I6) := by rw [m2, m6]
    _ = _ := by ring

lemma Band.gaussian_trunc (hq : Peak k q) (h : Band k p d a e) :
    |√(N k) * (∫ u in Set.Ioc 0 (1 / q), exp (-(N k / 2) * u ^ 2)) - √(π / 2)| ≤ 0.0000001 := by
  have hq0 := hq.pos
  have ha : 0 < 1 / q := by positivity
  have hp := h.pos
  have hi : IntegrableOn (fun u => exp (-(N k / 2) * u ^ 2)) (Set.Ioi (0 : ℝ)) :=
    (integrable_exp_neg_mul_sq (by positivity)).integrableOn
  have eu := setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hi.mono_set (show Set.Ioc 0 (1 / q) ⊆ Set.Ioi 0 from Set.Ioc_subset_Ioi_self))
    (hi.mono_set (Set.Ioi_subset_Ioi ha.le))
  rw [Set.Ioc_union_Ioi_eq_Ioi ha.le] at eu
  rw [← gm0 hp, eu, mul_add, sub_add_cancel_left, abs_neg, abs_of_nonneg
    (mul_nonneg (sqrt_nonneg _) (integral_nonneg fun _ => (exp_pos _).le))]
  have h1 := gauss_six_tail hp hq0
  refine (mul_le_mul_of_nonneg_left h1 (sqrt_nonneg _)).trans ?_
  rw [mul_left_comm, gm6 hp]
  calc _ = 15 * √(π / 2) * (q ^ 2 / N k) ^ 3 := by ring
    _ ≤ (15 : ℝ) * 1.26 * (0.035 ^ 2) ^ 3 := by
      gcongr
      exacts [root_hi, h.ratio hq]
    _ ≤ _ := by norm_num

lemma Band.conc_near (hq : Peak k q) (h : Band k p d a e) (φ : ℝ → ℝ) (c : ℝ)
    (hc : |c| ≤ 1 / 2) (hφ : ∀ u ∈ Set.Ioc 0 (π / 2), |φ u - c| ≤ 3 * u ^ 2)
    (hi : IntegrableOn (fun u => psi (kr k) u * φ u) (Set.Ioc 0 (π / 2))) :
    √(N k) * |(∫ u in Set.Ioc 0 (1 / q), psi (kr k) u * φ u) -
      c * ∫ u in Set.Ioc 0 (1 / q), exp (-(N k / 2) * u ^ 2)| ≤ 0.000002 := by
  have hp := h.pos
  have hq0 := hq.pos
  have ha : 0 < 1 / q := by positivity
  set G : ℝ → ℝ := fun u => exp (-(N k / 2) * u ^ 2)
  have hG : Integrable G := integrable_exp_neg_mul_sq (by positivity)
  have hsa : Set.Ioc 0 (1 / q) ⊆ Set.Ioi 0 := Set.Ioc_subset_Ioi_self
  have i1 := hi.mono_set (Set.Ioc_subset_Ioc le_rfl hq.end_le)
  have i2 : IntegrableOn (fun u => c * G u) (Set.Ioc 0 (1 / q)) := (hG.const_mul _).integrableOn
  have i3 : IntegrableOn (fun u => 3 * (u ^ 2 * G u)) (Set.Ioi (0 : ℝ)) := (gm_int hp 2).const_mul _
  have i4 : IntegrableOn (fun u => 2 * N k * (u ^ 4 * G u)) (Set.Ioi (0 : ℝ)) := (gm_int hp 4).const_mul _
  have ht : ∀ u ∈ Set.Ioc 0 (1 / q), |psi (kr k) u * φ u - c * G u| ≤
      3 * (u ^ 2 * G u) + 2 * N k * (u ^ 4 * G u) := by
    intro u hu
    have hu0 := hu.1
    have h1 (i) : |u * kr k i| ≤ 1 := by
      rw [abs_mul, abs_of_pos hu0]
      exact (mul_le_mul hu.2 (hq.bound i) (abs_nonneg _) ha.le).trans_eq (div_mul_cancel₀ _ hq0.ne')
    have h2 : |psi (kr k) u| ≤ G u := by
      refine (psi_le _ _).trans ?_
      have he : D (kr k) u ^ 2 = u ^ 2 * N k := by
        rw [D_sq_eq, N, mul_sum]
        exact sum_congr rfl fun i _ => by rw [dpi_eq ((h1 i).trans (by linarith [pi_gt_three])), sq_abs, mul_pow]
      rw [he]; unfold G; exact le_of_eq (by congr 1; ring)
    have h3 : |psi (kr k) u - G u| ≤ G u * (14.4 * N k * u ^ 4 / 6) :=
      (near_diff_le (kr k) (N := N k) rfl rfl h1).trans (by unfold G; gcongr; exact h.four)
    have h4 := hφ u ⟨hu.1, hu.2.trans hq.end_le⟩
    have h5 : 0 ≤ G u := (exp_pos _).le
    rw [show psi (kr k) u * φ u - c * G u = psi (kr k) u * (φ u - c) + c * (psi (kr k) u - G u) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc _ ≤ G u * (3 * u ^ 2) + 1 / 2 * (G u * (14.4 * N k * u ^ 4 / 6)) := by gcongr
      _ ≤ _ := by linarith [show 0 ≤ 2 * N k * (u ^ 4 * G u) by positivity]
  rw [← integral_const_mul, ← integral_sub i1 i2]
  have hh := abs_integral_le_integral_abs.trans (setIntegral_mono_on (i1.sub i2).abs
    ((i3.add i4).mono_set hsa) measurableSet_Ioc ht)
  have hh' := hh.trans (setIntegral_mono_set (i3.add i4) (Eventually.of_forall fun u => by
    simp only [Pi.add_apply, G]; positivity) (Eventually.of_forall hsa))
  simp only [Pi.add_apply, Pi.sub_apply] at hh'
  rw [integral_add i3 i4, integral_const_mul, integral_const_mul] at hh'
  refine (mul_le_mul_of_nonneg_left hh' (sqrt_nonneg _)).trans ?_
  unfold G
  rw [mul_add, mul_left_comm _ 3, mul_left_comm _ (2 * N k), gm2 hp, gm4 hp]
  calc _ = 9 * (1 / N k) * √(π / 2) := by field_simp; ring
    _ ≤ 9 * (0.00034 ^ 2) * 1.26 := by gcongr 9 * ?_ * ?_; exacts [h.inv, root_hi]
    _ ≤ _ := by norm_num

theorem Band.concentration (h : Band k p d a e) (φ : ℝ → ℝ) (c : ℝ)
    (hc : |c| ≤ 1 / 2) (hm : Measurable φ) (hφ : ∀ u ∈ Set.Ioc 0 (π / 2), |φ u - c| ≤ 3 * u ^ 2) :
    IntegrableOn (fun u => psi (kr k) u * φ u) (Set.Ioc 0 (π / 2)) ∧
    |√(N k) * (∫ u in Set.Ioc 0 (π / 2), psi (kr k) u * φ u) - c * √(π / 2)| ≤ 0.000005 + 0.00192 * e := by
  obtain ⟨q, hq⟩ := h.peak_exists
  have hq0 := hq.pos
  have ha : 0 < 1 / q := by positivity
  have hb : ∀ u ∈ Set.Ioc 0 (π / 2), |φ u| ≤ 8 := by
    intro u hu
    have h1 : u ≤ 1.58 := by linarith [hu.2, pi_lt_d2]
    linarith [abs_sub_abs_le_abs_sub (φ u) c, hφ u hu, pow_le_pow_left₀ hu.1.le h1 2]
  have hi : IntegrableOn (fun u => psi (kr k) u * φ u) (Set.Ioc 0 (π / 2)) := by
    refine Measure.integrableOn_of_bounded (M := 8) (by simp) ((psi_cont _).measurable.mul hm).aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with u hu
    rw [norm_mul, norm_eq_abs, norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) (psi_abs_le_one _ _)).trans (hb _ hu)
  refine ⟨hi, ?_⟩
  have h1 := h.conc_near hq φ c hc hφ hi
  have h2 := h.conc_far hq φ hi hb
  have h3 := mul_le_mul hc (h.gaussian_trunc hq) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h3
  rw [← abs_of_nonneg (sqrt_nonneg (N k)), ← abs_mul] at h1 h2
  have eu := setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hi.mono_set (Set.Ioc_subset_Ioc le_rfl hq.end_le)) (hi.mono_set (Set.Ioc_subset_Ioc ha.le le_rfl))
  rw [Set.Ioc_union_Ioc_eq_Ioc ha.le hq.end_le] at eu
  rw [eu]
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith

lemma Band.radial (h : Band k p d a e) :
    √(π / 2) * (N k + theta k / 12) - √(N k) * (2 / π) - (0.000045 + 0.0004 * e) ≤
      √(N k) * ∫ u in Set.Ioc 0 (π / 2), (1 - psi (kr k) u) / u ^ 2 := by
  obtain ⟨q, hq⟩ := h.peak_exists
  have hN := h.pos
  have hq0 := hq.pos
  have hq1 := hq.bound
  have hq3 := hq.one
  have hs := sqrt_pos.2 hN
  have ha0 : 0 < 1 / q := by positivity
  have ha2 : 1 / q ≤ π / 2 := by
    have : 1 / q ≤ 1 := by rw [div_le_one hq0]; exact hq3
    linarith [pi_gt_three]
  have hd := diff_int (kr k) hN
  have hg := (one_sub_gauss_scaled hN).1
  have hI0 : Set.Ioc 0 (π / 2) ⊆ Set.Ioi 0 := fun u hu => hu.1
  have A2 : ∫ u in Set.Ioc 0 (π / 2), (1 - psi (kr k) u) / u ^ 2 = (∫ u in Set.Ioc 0 (π / 2), (1 - exp (-(N k / 2) * u ^ 2)) / u ^ 2)
      + ∫ u in Set.Ioc 0 (π / 2), (exp (-(N k / 2) * u ^ 2) - psi (kr k) u) / u ^ 2 := by
    rw [← integral_add (hg.mono_set hI0) (hd.mono_set hI0)]
    exact integral_congr_ae (Eventually.of_forall fun u => by simp only; ring)
  have A3 := setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hd.mono_set fun u (hu : u ∈ Set.Ioc 0 (1 / q)) => hu.1) (hd.mono_set fun u (hu : u ∈ Set.Ioc (1 / q) (π / 2)) => ha0.trans hu.1)
  rw [Set.Ioc_union_Ioc_eq_Ioc ha0.le ha2] at A3
  have A4 := h.radial_far hq
  have A8 := near_four (kr k) (N := N k) rfl rfl hN hq0 hq1
  have hb : theta k = (∑ i, kr k i ^ 4) / N k := rfl
  rw [← hb] at A8
  have hb0 := h.theta_pos
  have B4 : theta k * 15 * √(π / 2) / 12 * (q ^ 2 / N k) ^ 2 ≤ 14.4 * 15 * 1.26 / 12 * (0.035 ^ 2) ^ 2 := by
    gcongr ?_ * 15 * ?_ / 12 * ?_ ^ 2
    exacts [h.fourth, root_hi, h.ratio hq]
  have B5 : theta k ^ 2 * 15 * √(π / 2) / 288 / N k ≤ 14.4 ^ 2 * 15 * 1.26 / 288 * 0.00034 ^ 2 := by
    rw [div_eq_mul_one_div _ (N k)]
    gcongr ?_ ^ 2 * 15 * ?_ / 288 * ?_
    exacts [h.fourth, root_hi, h.inv]
  have A9 := mul_le_mul_of_nonneg_left (gauss_part hN) hs.le
  rw [mul_sub, ← mul_assoc, mul_self_sqrt hN.le] at A9
  rw [A2, A3, mul_add, mul_add]
  linarith

theorem Band.first (h : Band k p d a e) (he : e = 0 ∨ (e = 1 ∧ p = 0)) :
    N k + theta k / 12 - ep p - (0.0001 + 0.0018 * e) ≤ Ex (fun x => |lin (kr k) x|) / P k := by
  have hN := h.pos
  have hp := Ppos hN
  rw [le_div_iff₀ hp, mul_comm, P, z, mul_one_div, ep]
  set c0 := √(π / 2) with hc0
  have hc0p : 0 < c0 := sqrt_pos.2 (by positivity)
  obtain ⟨c1, h2⟩ := h.concentration (fun u => 1 / sin u ^ 2 - 1 / u ^ 2) (1 / 3)
    (by norm_num) (by fun_prop) fun u hu => cosec_bound hu
  obtain ⟨d1, h3⟩ := h.concentration (fun u => 1 / (1 + cos u)) (1 / 2)
    (by norm_num) (by fun_prop) fun u hu => by linarith [cosp_bound hu, sq_nonneg u]
  have h1 := h.radial
  have hs := sqrt_pos.2 hN
  set I := Set.Ioc 0 (π / 2) with hI
  set o : ℝ := if p = 0 then 0 else 1 with ho
  have hpz : ((p : ℕ) : ℤ) = 0 ↔ p = 0 := by rw [Nat.cast_eq_zero, Fin.val_eq_zero_iff]
  have hE := Ex_abs_fold k _ h.par
  change Ex (fun x => |lin (kr k) x|) = 2 / π * ∫ u in I, (1 - psi (kr k) u * gA (p : ℕ) u) / sin u ^ 2 at hE
  have ipsi : IntegrableOn (fun u => (1 - psi (kr k) u) / u ^ 2) I := (one_sub_psi_int (kr k)).mono_set fun u hu => hu.1
  have ih : IntegrableOn (fun u => 1 / sin u ^ 2 - 1 / u ^ 2) I := cosec_integrable
  have e1 : ∫ u in I, (1 - psi (kr k) u * gA (p : ℕ) u) / sin u ^ 2
      = (∫ u in I, (1 - psi (kr k) u) / u ^ 2) + (∫ u in I, (1 / sin u ^ 2 - 1 / u ^ 2))
        - (∫ u in I, psi (kr k) u * (1 / sin u ^ 2 - 1 / u ^ 2)) + o * ∫ u in I, psi (kr k) u * (1 / (1 + cos u)) := by
    have s1 : IntegrableOn (fun u => (1 - psi (kr k) u) / u ^ 2 + (1 / sin u ^ 2 - 1 / u ^ 2)) I := ipsi.add ih
    have s2 : IntegrableOn (fun u => (1 - psi (kr k) u) / u ^ 2 + (1 / sin u ^ 2 - 1 / u ^ 2)
      - psi (kr k) u * (1 / sin u ^ 2 - 1 / u ^ 2)) I := s1.sub c1
    rw [← integral_const_mul, ← integral_add ipsi ih, ← integral_sub s1 c1, ← integral_add s2 (d1.const_mul o)]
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
  have h4 : c0 * (N k + theta k / 12 - (if p = 0 then 1 / 3 else -(1 / 6)) - (0.0001 + 0.0018 * e))
      ≤ √(N k) * ∫ u in I, (1 - psi (kr k) u * gA (p : ℕ) u) / sin u ^ 2 := by
    rw [e1, e2]
    have h2' := (abs_le.1 h2).2
    have h3' := (abs_le.1 h3).1
    simp only [ho]
    have hc : 1.25 ≤ c0 := root_lo
    rcases he with he | ⟨he, hp0⟩
    · rw [he] at h1 h2' h3' ⊢
      split_ifs <;> linarith
    · rw [he] at h1 h2' ⊢
      rw [ite_eq_left hp0, ite_eq_left hp0]
      linarith
  rw [hE, div_mul_eq_mul_div, div_le_iff₀ hs, hk, mul_assoc, mul_assoc, mul_comm _ (√(N k))]
  gcongr

end Halfspace.Z
