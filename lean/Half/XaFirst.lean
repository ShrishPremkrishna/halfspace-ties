import Half.XaConcentration

/-! # A lower bound for the first absolute moment of the integer form -/

namespace Halfspace.X
open Real Finset Filter MeasureTheory
variable {n : ℕ} {k : Fin n → ℤ} {p : Fin 2} {d : ℝ}

lemma radial (h : Profile k p d) :
    √(π / 2) * (N k + theta k / 12) - √(N k) * (2 / π) - 7 / 10 ^ 8 ≤
      √(N k) * ∫ u in Set.Ioc 0 (π / 2), (1 - psi (kr k) u) / u ^ 2 := by
  obtain ⟨q, hq⟩ := peak_exists h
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
  have h7 := peak_half hq h
  have A4 := mul_le_mul_of_nonneg_left (far_part (kr k) hN ha0 (π / 2)) hs.le
  have A8 := near_part (kr k) (N := N k) rfl rfl hN hq0 hq1
  have hb : theta k = (∑ i, kr k i ^ 4) / N k := rfl
  rw [← hb] at A8
  have hb0 := profile_theta h
  have B4 : theta k * √(π / 2) / 4 * (q ^ 2 / N k) ≤ 10 * 1.26 / 4 * 0.00014 ^ 2 := by
    gcongr ?_ * ?_ / 4 * ?_
    exacts [h.fourth, root_hi, hq.ratio h]
  have B5 : theta k ^ 2 * 15 * √(π / 2) / 288 / N k ≤ 10 ^ 2 * 15 * 1.26 / 288 * (4 / 10 ^ 16) := by
    rw [div_eq_mul_one_div _ (N k)]
    gcongr ?_ ^ 2 * 15 * ?_ / 288 * ?_
    exacts [h.fourth, root_hi, profile_inv h]
  have A9 := mul_le_mul_of_nonneg_left (gauss_part hN) hs.le
  rw [mul_sub, ← mul_assoc, mul_self_sqrt hN.le] at A9
  rw [A2, A3, mul_add, mul_add]
  linarith

theorem first (h : Profile k p d) :
    N k + theta k / 12 - ep p - 1 / 10 ^ 7 ≤ Ex (fun x => |lin (kr k) x|) / P k := by
  have hN := h.pos
  have hp := profile_P h
  rw [le_div_iff₀ hp, mul_comm, P, z, mul_one_div, ep]
  set c0 := √(π / 2) with hc0
  have hc0p : 0 < c0 := sqrt_pos.2 (by positivity)
  obtain ⟨c1, h2⟩ := concentration h (fun u => 1 / sin u ^ 2 - 1 / u ^ 2) (1 / 3)
    (by norm_num) (by fun_prop) fun u hu => cosec_bound hu
  obtain ⟨d1, h3⟩ := concentration h (fun u => 1 / (1 + cos u)) (1 / 2)
    (by norm_num) (by fun_prop) fun u hu => by linarith [cosp_bound hu, sq_nonneg u]
  have h1 := radial h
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
  have h4 : c0 * (N k + theta k / 12 - (if p = 0 then 1 / 3 else -(1 / 6)) - 1 / 10 ^ 7)
      ≤ √(N k) * ∫ u in I, (1 - psi (kr k) u * gA (p : ℕ) u) / sin u ^ 2 := by
    rw [e1, e2]
    have h2' := (abs_le.1 h2).2
    have h3' := (abs_le.1 h3).1
    simp only [ho]
    split_ifs <;> nlinarith [root_lo]
  rw [hE, div_mul_eq_mul_div, div_le_iff₀ hs, hk, mul_assoc, mul_assoc, mul_comm _ (√(N k))]
  gcongr

end Halfspace.X
