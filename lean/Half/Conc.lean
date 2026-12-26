import Half.Fold
import Half.Moments

/-! # The product of cosines is concentrated at zero -/

namespace Halfspace

open Real Filter Topology MeasureTheory Finset

variable {n : ℕ → ℕ}

/-- Against a function with the limit `φ0` at zero, the product acts like `φ0 √(π / 2N)`. -/
theorem Lat.conc (L : Lat n) (φ : ℝ → ℝ) (φ0 K : ℝ) (hφ : Measurable φ) (hb : ∀ u ∈ Set.Ioc 0 (π / 2), |φ u - φ0| ≤ K * u ^ 2) :
    (∀ m, IntegrableOn (fun u => psi (L.kr m) u * φ u) (Set.Ioc 0 (π / 2))) ∧ ∀ ε > 0, ∀ᶠ m in atTop,
      |√(L.N m) * (∫ u in Set.Ioc 0 (π / 2), psi (L.kr m) u * φ u) - φ0 * √(π / 2)| ≤ ε := by
  have hK : 0 ≤ K := by
    have := (abs_nonneg _).trans (hb 1 ⟨one_pos, by linarith [pi_gt_three]⟩); simpa using this
  set Kφ := |φ0| + K * (π / 2) ^ 2 with hKφ
  have hKp : 0 ≤ Kφ := by positivity
  have hφb : ∀ u ∈ Set.Ioc 0 (π / 2), |φ u| ≤ Kφ := fun u hu => by
    calc |φ u| = |φ0 + (φ u - φ0)| := by ring_nf
      _ ≤ |φ0| + K * u ^ 2 := (abs_add_le _ _).trans (by gcongr; exact hb u hu)
      _ ≤ _ := by have := hu.1; have := hu.2; rw [hKφ]; gcongr
  have hint : ∀ m, IntegrableOn (fun u => psi (L.kr m) u * φ u) (Set.Ioc 0 (π / 2)) := fun m => by
    refine Measure.integrableOn_of_bounded (M := Kφ) (by simp) ((psi_cont _).measurable.mul hφ).aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with u hu
    rw [norm_mul, norm_eq_abs, norm_eq_abs]
    calc _ ≤ 1 * Kφ := by gcongr; exacts [psi_abs_le_one _ _, hφb u hu]
      _ = _ := one_mul _
  refine ⟨hint, fun ε hε => ?_⟩
  obtain ⟨S0, hS0⟩ := L.tail (c := 1 / 2) (by norm_num) (ε / (4 * (Kφ + 1))) (by positivity)
  set S : ℝ := max S0 (max (8 * (|φ0| + 1) / ε) 1) with hS
  have hS1 : 1 ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  have hS2 : 8 * (|φ0| + 1) / ε ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have hS3 : S0 ≤ S := le_max_left _ _
  have hSp : 0 < S := by linarith
  set e2 : ℝ := ε / (4 * S * (|φ0| + 1)) with he2
  have he2p : 0 < e2 := by positivity
  obtain ⟨μ, hμ, hprod⟩ := cos_prod_unif (S ^ 2) he2p
  filter_upwards [hS0, L.N_pos, L.entry_small (μ / S) (by positivity), L.sqrtN_top.eventually_gt_atTop S,
    (L.inv_small (K * S ^ 3)).eventually (ge_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))] with m h1 hN h3 h4 h5
  have hs := sqrt_pos.2 hN
  have hss := mul_self_sqrt hN.le
  set s := √(L.N m) with hsd
  set G : ℝ → ℝ := fun u => exp (-(L.N m / 2) * u ^ 2) with hG
  have hGi : Integrable G := integrable_exp_neg_mul_sq (by positivity)
  set a := S / s with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ π / 2 := by rw [ha, div_le_iff₀ hs]; nlinarith [pi_gt_three]
  have near : ∀ u ∈ Set.Ioc 0 a, |psi (L.kr m) u - G u| ≤ e2 := fun u hu => by
    have hus : u * s ≤ S := by have := hu.2; rwa [ha, le_div_iff₀ hs] at this
    have q1 := hprod (n m) (fun i => u * L.kr m i) 0 ?_ (by simp; positivity) ?_ (by simp [hμ.le])
    · have e1 : dot (fun i => u * L.kr m i) (fun i => u * L.kr m i) = u ^ 2 * L.N m := by
        rw [dot_self_eq, Lat.N, mul_sum]; exact sum_congr rfl fun i _ => by ring
      rw [e1, show -(u ^ 2 * L.N m) / 2 = -(L.N m / 2) * u ^ 2 by ring] at q1
      simp only [Pi.zero_apply, add_zero, cos_zero, prod_const_one, mul_one] at q1
      exact q1.le
    · rw [dot_self_eq]
      calc ∑ i, (u * L.kr m i) ^ 2 = (u * s) ^ 2 := by
            rw [mul_pow, hsd, sq_sqrt hN.le, Lat.N, mul_sum]; exact sum_congr rfl fun i _ => by ring
        _ ≤ _ := by have := hu.1; gcongr
    · intro i
      rw [abs_mul, abs_of_pos hu.1]
      calc _ ≤ u * (μ / S * s) := by have := hu.1; gcongr; exact h3 i
        _ = μ / S * (u * s) := by ring
        _ ≤ μ / S * S := by gcongr
        _ = _ := by field_simp
  have hs1 : Set.Ioc 0 a ⊆ Set.Ioc 0 (π / 2) := Set.Ioc_subset_Ioc_right ha1
  have hs2 : Set.Ioc a (π / 2) ⊆ Set.Ioc 0 (π / 2) := Set.Ioc_subset_Ioc_left ha0.le
  have I1 : |∫ u in Set.Ioc 0 a, (psi (L.kr m) u * φ u - φ0 * G u)| ≤ (K * a ^ 2 + |φ0| * e2) * a := by
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ioc 0 a) (C := K * a ^ 2 + |φ0| * e2)
      (f := fun u => psi (L.kr m) u * φ u - φ0 * G u) (by simp) fun u hu => by
        rw [norm_eq_abs, show psi (L.kr m) u * φ u - φ0 * G u = psi (L.kr m) u * (φ u - φ0) + φ0 * (psi (L.kr m) u - G u) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        calc _ ≤ 1 * (K * u ^ 2) + |φ0| * e2 := by
              gcongr
              exacts [psi_abs_le_one _ _, hb u (hs1 hu), near u hu]
          _ ≤ _ := by rw [one_mul]; have := hu.1; have := hu.2; gcongr
    simpa [abs_of_pos ha0, ha0.le] using this
  have I2 : |∫ u in Set.Ioc a (π / 2), psi (L.kr m) u * φ u| ≤ Kφ * (ε / (4 * (Kφ + 1)) / s) := by
    have hEc := exp_D_cont (L.kr m) (1 / 2)
    have i3 : IntegrableOn (fun u => exp (-(1 / 2) * D (L.kr m) u ^ 2) * Kφ) (Set.Ioc a (π / 2)) :=
      ((hEc.mul_const _).integrableOn_Icc (a := 0) (b := π / 2)).mono_set fun u hu => ⟨(ha0.trans hu.1).le, hu.2⟩
    refine (abs_integral_le_integral_abs).trans ?_
    refine (setIntegral_mono_on ((hint m).mono_set hs2).abs i3 measurableSet_Ioc fun u hu => ?_).trans ?_
    · rw [abs_mul]; gcongr
      exacts [psi_le _ _, hφb u (hs2 hu)]
    rw [integral_mul_const, mul_comm]
    gcongr
    rw [le_div_iff₀ hs, mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hs.le) h1
    have hsub : {u | u ∈ Set.Icc 0 π ∧ S0 ≤ min u (π - u) * s} ⊆ Set.Icc 0 π := fun u hu => hu.1
    refine setIntegral_mono_set ((hEc.integrableOn_Icc (a := 0) (b := π)).mono_set hsub) (Eventually.of_forall fun u => (exp_pos _).le)
      (Eventually.of_forall fun u (hu : u ∈ Set.Ioc a (π / 2)) => ?_)
    · have hu0 : 0 < u := ha0.trans hu.1
      refine ⟨⟨hu0.le, by linarith [hu.2, pi_pos]⟩, ?_⟩
      rw [min_eq_left (by linarith [hu.2])]
      have := hu.1
      rw [ha, div_lt_iff₀ hs] at this
      exact hS3.trans this.le
  have I3 : |φ0 * ∫ u in Set.Ioi a, G u| ≤ |φ0| * (2 / S / s) := by
    rw [abs_mul, abs_of_nonneg (integral_nonneg fun u => (exp_pos _).le)]
    gcongr
    rw [le_div_iff₀ hs, mul_comm]; exact gauss_tail hN hSp
  have e5 : ∫ u in Set.Ioi 0, G u = (∫ u in Set.Ioc 0 a, G u) + ∫ u in Set.Ioi a, G u := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hGi.integrableOn hGi.integrableOn, Set.Ioc_union_Ioi_eq_Ioi ha0.le]
  have e6 : ∫ u in Set.Ioc 0 (π / 2), psi (L.kr m) u * φ u
      = (∫ u in Set.Ioc 0 a, psi (L.kr m) u * φ u) + ∫ u in Set.Ioc a (π / 2), psi (L.kr m) u * φ u := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc ((hint m).mono_set hs1) ((hint m).mono_set hs2),
      Set.Ioc_union_Ioc_eq_Ioc ha0.le ha1]
  have e7 : s * (∫ u in Set.Ioc 0 (π / 2), psi (L.kr m) u * φ u) - φ0 * √(π / 2)
      = s * ((∫ u in Set.Ioc 0 a, (psi (L.kr m) u * φ u - φ0 * G u)) + (∫ u in Set.Ioc a (π / 2), psi (L.kr m) u * φ u) - φ0 * ∫ u in Set.Ioi a, G u) := by
    rw [← gm0 hN, e5, e6, integral_sub ((hint m).mono_set hs1) (hGi.integrableOn.const_mul _), integral_const_mul]; ring
  rw [e7, abs_mul, abs_of_pos hs]
  have hS4 : |φ0| * (2 / S) ≤ ε / 4 := by
    rw [div_le_iff₀ hε] at hS2
    rw [mul_div_assoc', div_le_iff₀ hSp]; linarith
  have b1 : |φ0| * (e2 * S) ≤ ε / 4 := by
    rw [he2, show |φ0| * (ε / (4 * S * (|φ0| + 1)) * S) = ε / 4 * (|φ0| / (|φ0| + 1)) by field_simp]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  have b2 : Kφ * (ε / (4 * (Kφ + 1))) ≤ ε / 4 := by
    rw [show Kφ * (ε / (4 * (Kφ + 1))) = ε / 4 * (Kφ / (Kφ + 1)) by field_simp]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  calc _ ≤ s * ((K * a ^ 2 + |φ0| * e2) * a + Kφ * (ε / (4 * (Kφ + 1)) / s) + |φ0| * (2 / S / s)) := by
        gcongr
        exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add I1 I2)) I3)
    _ = K * S ^ 3 / (s * s) + |φ0| * (e2 * S) + Kφ * (ε / (4 * (Kφ + 1))) + |φ0| * (2 / S) := by rw [ha]; field_simp
    _ ≤ ε / 4 + ε / 4 + ε / 4 + ε / 4 := by rw [hss]; gcongr
    _ = _ := by ring

/-! ### The two functions of the first moment -/

lemma sin_upper5 {u : ℝ} (hu : 0 ≤ u) : sin u ≤ u - u ^ 3 / 6 + u ^ 5 / 120 := sin_upper hu

lemma cosec_bound {u : ℝ} (hu : u ∈ Set.Ioc 0 (π / 2)) : |(1 / sin u ^ 2 - 1 / u ^ 2) - 1 / 3| ≤ 3 * u ^ 2 := by
  have h0 := hu.1
  have hs := sin_pos' hu
  have hsu : sin u ≤ u := sin_le h0.le
  have hpos := cosec_nonneg h0 hs
  rcases le_total u 1 with h1 | h1
  · have a1 := (sin_gt_sub_cube h0).le
    have a2 := sin_upper h0.le
    have u2 : u ^ 2 ≤ 1 := pow_le_one₀ h0.le h1
    have b0 : 0 ≤ u - u ^ 3 / 6 := by nlinarith [mul_nonneg h0.le (sub_nonneg.2 u2)]
    have q1 : (u - u ^ 3 / 6) ^ 2 ≤ sin u ^ 2 := by gcongr
    have q2 : sin u ^ 2 ≤ (u - u ^ 3 / 6 + u ^ 5 / 120) ^ 2 := by gcongr
    have q3 : sin u ^ 2 ≤ u ^ 2 := by gcongr
    have hS : 0 < sin u ^ 2 := by positivity
    have e : (1 / sin u ^ 2 - 1 / u ^ 2) - 1 / 3 = (3 * (u ^ 2 - sin u ^ 2) - u ^ 2 * sin u ^ 2) / (3 * u ^ 2 * sin u ^ 2) := by field_simp
    have p4 : 0 < u ^ 4 := by positivity
    have p6 : u ^ 6 ≤ u ^ 4 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
    have p8 : u ^ 8 ≤ u ^ 6 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
    have p10 : u ^ 10 ≤ u ^ 8 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
    have p6' : 0 < u ^ 6 := by positivity
    have p8' : 0 < u ^ 8 := by positivity
    have p10' : 0 < u ^ 10 := by positivity
    have r1 : u ^ 2 / 2 ≤ sin u ^ 2 := by nlinarith
    rw [e, abs_div, abs_of_pos (by positivity : 0 < 3 * u ^ 2 * sin u ^ 2), div_le_iff₀ (by positivity)]
    have r2 : 9 / 2 * u ^ 6 ≤ 3 * u ^ 2 * (3 * u ^ 2 * sin u ^ 2) := by
      calc _ = 9 * u ^ 4 * (u ^ 2 / 2) := by ring
        _ ≤ 9 * u ^ 4 * sin u ^ 2 := by gcongr
        _ = _ := by ring
    refine le_trans ?_ r2
    have m1 := mul_le_mul_of_nonneg_left q1 (sq_nonneg u)
    have m2 := mul_le_mul_of_nonneg_left q3 (sq_nonneg u)
    rw [abs_le]; constructor <;> nlinarith
  · have hsin : 2 / π * u ≤ sin u := mul_le_sin h0.le hu.2
    have b1 : 1 / sin u ^ 2 ≤ 3 := by
      have : 2 / π ≤ sin u := le_trans (by rw [le_mul_iff_one_le_right (by positivity)]; exact h1) hsin
      rw [div_le_iff₀ (by positivity)]
      have h5 : (2 / π) ^ 2 ≤ sin u ^ 2 := by gcongr
      have h6 : 1 / 3 ≤ (2 / π) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith [pi_lt_d2, pi_gt_three]
      linarith
    have b2 : 0 < 1 / u ^ 2 := by positivity
    have : 1 ≤ u ^ 2 := one_le_pow₀ h1
    rw [abs_le]; constructor <;> nlinarith

lemma cosp_bound {u : ℝ} (hu : u ∈ Set.Ioc 0 (π / 2)) : |1 / (1 + cos u) - 1 / 2| ≤ 1 * u ^ 2 := by
  have hc := cos_nonneg' hu
  have h1 := one_sub_sq_div_two_le_cos (x := u)
  have h2 := cos_le_one u
  have e : 1 / (1 + cos u) - 1 / 2 = (1 - cos u) / (2 * (1 + cos u)) := by field_simp; ring
  rw [e, abs_of_nonneg (div_nonneg (by linarith) (by positivity)), div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg u, mul_nonneg (sq_nonneg u) hc]

end Halfspace
