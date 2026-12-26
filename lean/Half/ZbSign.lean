import Half.ZbBand

/-! # The signed moment in a direction perpendicular to the integer form -/

namespace Halfspace.Z
open Real Finset Filter MeasureTheory X
variable {n : ℕ} {k : Fin n → ℤ} {p : Fin 2} {d a e q u : ℝ}

lemma sin_remainder {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) :
    |sin y - y * cos y| ≤ y ^ 3 / 3 := by
  have hh := le_of_deriv_nonneg (f := fun x => x ^ 3 / 3 - (sin x - x * cos x))
    (f' := fun x => x * (x - sin x)) (b := y)
    (fun x => by
      have h := ((hasDerivAt_pow 3 x).div_const 3).sub
        ((hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (hasDerivAt_cos x)))
      refine h.congr_deriv ?_
      simp; ring) (by simp) (fun x hx _ => mul_nonneg hx (sub_nonneg.mpr (sin_le hx))) y hy le_rfl
  have hc : 0 ≤ cos y := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos])
    (by linarith [pi_gt_three])
  have hl := tan_quartic hy (by linarith [pi_gt_three])
  rw [abs_le]
  constructor <;> linarith [mul_nonneg hc (pow_nonneg hy 3), pow_nonneg hy 3]

lemma Band.deleted (h : Band k p d a e) (hq : Peak k q) (hu : u ∈ Set.Ioc 0 (1 / q)) (i : Fin n) :
    |∏ j ∈ univ.erase i, cos (u * kr k j)| ≤ exp (-(0.99 * N k / 2) * u ^ 2) := by
  have hu0 := hu.1
  have hq0 := hq.pos
  have hp := h.pos
  have hu1 (j) : |u * kr k j| ≤ 1 := by
    rw [abs_mul, abs_of_pos hu0]
    exact (mul_le_mul hu.2 (hq.bound j) (abs_nonneg _) (by positivity)).trans_eq
      (div_mul_cancel₀ _ hq0.ne')
  have h1 : kr k i ^ 2 ≤ 0.01 * N k := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hq.bound i) 2
    rw [sq_abs] at hh
    linarith [(div_le_iff₀ hp).mp (h.ratio hq)]
  rw [abs_prod]
  calc _ ≤ ∏ j ∈ univ.erase i, exp (-(u * kr k j) ^ 2 / 2) := by
          refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => ?_
          have he := abs_cos_le (u * kr k j)
          rwa [dpi_eq ((hu1 j).trans (by linarith [pi_gt_three])), sq_abs] at he
    _ ≤ _ := by
      rw [← exp_sum, ← sum_div, sum_neg_distrib, exp_le_exp]
      simp only [mul_pow, ← mul_sum]
      have he : kr k i ^ 2 + (∑ j ∈ univ.erase i, kr k j ^ 2) = N k :=
        add_sum_erase _ _ (mem_univ i)
      linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg u),
        congrArg (fun t => u ^ 2 * t) he]

lemma Band.cube_sum (h : Band k p d a e) (hq : Peak k q) (v : Fin n → ℝ) (hv : dot v v = 1) :
    ∑ i, |v i| * kr k i ^ 3 ≤ q * √(theta k * N k) := by
  have hq0 := hq.pos
  have ht := h.theta_pos
  have hp := h.pos
  refine le_of_sq_le_sq ?_ (by positivity)
  calc _ ≤ (∑ i, |v i| ^ 2) * ∑ i, (kr k i ^ 3) ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ 1 * ∑ i, q ^ 2 * kr k i ^ 4 := by
      gcongr with i
      · simp only [sq_abs]; rw [← dot_self_eq, hv]
      · calc (kr k i ^ 3) ^ 2 = |kr k i| ^ 2 * kr k i ^ 4 := by rw [sq_abs]; ring
          _ ≤ _ := by gcongr; exact hq.bound i
    _ = _ := by rw [← mul_sum, mul_pow, sq_sqrt (by positivity), theta_mul hp, one_mul]

lemma Band.sign_point (h : Band k p d a e) (hq : Peak k q) (v : Fin n → ℝ)
    (hv : dot v v = 1) (hk : dot (kr k) v = 0) (hu : u ∈ Set.Ioc 0 (1 / q)) :
    |sQ (kr k) v u * gS (p : ℕ) u| ≤
      q * √(theta k * N k) / 3 * (u ^ 2 * exp (-(0.99 * N k / 2) * u ^ 2) +
        u ^ 4 * exp (-(0.99 * N k / 2) * u ^ 2)) := by
  have hu0 := hu.1
  have hq0 := hq.pos
  let G := exp (-(0.99 * N k / 2) * u ^ 2)
  have hg : 0 < G := exp_pos _
  have he : sQ (kr k) v u = ∑ i, v i * ((sin (u * kr k i) - u * kr k i * cos (u * kr k i)) *
      ∏ j ∈ univ.erase i, cos (u * kr k j)) := by
    rw [sQ_eq, ← sub_zero (∑ i, _), ← mul_zero (u * psi (kr k) u), ← hk, dot, mul_sum,
      ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [psi, ← mul_prod_erase univ _ (mem_univ i)]
    ring
  have hs : |sQ (kr k) v u| ≤ u ^ 3 / 3 * G * (q * √(theta k * N k)) := by
    rw [he]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left (h.cube_sum hq v hv) (by positivity :
        0 ≤ u ^ 3 / 3 * G)))
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have h0 := kr_nonneg h.nn i
    have h1 : u * kr k i ≤ 1 := (mul_le_mul hu.2 ((le_abs_self _).trans (hq.bound i)) h0
      (by positivity)).trans_eq (div_mul_cancel₀ _ hq0.ne')
    rw [abs_mul, abs_mul]
    calc _ ≤ |v i| * ((u * kr k i) ^ 3 / 3 * G) := mul_le_mul_of_nonneg_left
          (mul_le_mul (sin_remainder (by positivity) h1) (h.deleted hq hu i)
            (abs_nonneg _) (by positivity)) (abs_nonneg _)
      _ = _ := by ring
  have hb := (gS_bounds (p : ℕ) ⟨hu.1, hu.2.trans hq.end_le⟩).2
  have ht : |gS (p : ℕ) u| ≤ (1 + u ^ 2) / u := by
    rw [le_div_iff₀ hu0, mul_comm, ← show |u * gS (p : ℕ) u| = u * |gS (p : ℕ) u| by rw [abs_mul, abs_of_pos hu0]]
    linarith [abs_sub_abs_le_abs_sub (u * gS (p : ℕ) u) 1, abs_one (α := ℝ)]
  rw [abs_mul]
  refine (mul_le_mul hs ht (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold G
  field_simp

lemma Band.sign_near (h : Band k p d a e) (hq : Peak k q) (v : Fin n → ℝ)
    (hv : dot v v = 1) (hk : dot (kr k) v = 0) :
    √(N k) * |∫ u in Set.Ioc 0 (1 / q), sQ (kr k) v u * gS (p : ℕ) u| ≤
      √(π / 2) * (0.36 * d * √(theta k)) := by
  have hn := h.pos
  have hs := sqrt_pos.mpr hn
  have ht := h.theta_pos
  have hq0 := hq.pos
  have hm : 0 < 0.99 * N k := by positivity
  have h2 := gm_int hm 2
  have h4 := gm_int hm 4
  have hj : IntegrableOn (fun u => q * √(theta k * N k) / 3 *
      (u ^ 2 * exp (-(0.99 * N k / 2) * u ^ 2) + u ^ 4 * exp (-(0.99 * N k / 2) * u ^ 2)))
      (Set.Ioi 0) := (h2.add h4).const_mul _
  have hsub : Set.Ioc 0 (1 / q) ⊆ Set.Ioi 0 := Set.Ioc_subset_Ioi_self
  have hi := integral_mono_of_nonneg (f := fun u => |sQ (kr k) v u * gS (p : ℕ) u|)
    (Eventually.of_forall fun _ => abs_nonneg _) (hj.mono_set hsub)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu using h.sign_point hq v hv hk hu)
  have hb := abs_integral_le_integral_abs.trans (hi.trans (setIntegral_mono_set hj
    (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall hsub)))
  rw [integral_const_mul, integral_add h2 h4] at hb
  refine (mul_le_mul_of_nonneg_left hb hs.le).trans ?_
  apply le_of_mul_le_mul_left _ (show 0 < √(0.99 : ℝ) by positivity)
  rw [← mul_assoc, ← sqrt_mul (by norm_num), mul_left_comm _ (_ / 3), mul_add, gm2 hm, gm4 hm]
  have hz : q * √(theta k * N k) / N k ≤ d * √(theta k) := by
    rw [sqrt_mul ht.le]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (h.scaled hq) (sqrt_nonneg _))
    rw [z]
    field_simp
    rw [sq_sqrt hn.le]
  have hc : 0.99 ≤ √(0.99 : ℝ) := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hd : 0 ≤ d := (show 0 ≤ z k * q by unfold z; positivity).trans (h.scaled hq)
  have hh : (1 / 0.99 + 3 / 0.99 ^ 2 * (1 / N k)) / 3 ≤ √0.99 * 0.36 := by
    linarith [h.inv]
  calc _ = √(π / 2) * (q * √(theta k * N k) / N k) *
            ((1 / 0.99 + 3 / 0.99 ^ 2 * (1 / N k)) / 3) := by field_simp
    _ ≤ √(π / 2) * (d * √(theta k)) * (√0.99 * 0.36) := by gcongr
    _ = _ := by ring

lemma Band.sign_mid (hq : Peak k q) (h : Band k p d a e) (v : Fin n → ℝ) (hv : dot v v ≤ 1)
    (j : ℤ) (hi : IntegrableOn (fun u => sQ (kr k) v u * gS j u) (Set.Ioc (1 / q) a)) :
    √(N k) * |∫ u in Set.Ioc (1 / q) a, sQ (kr k) v u * gS j u| ≤ 1 / 10 ^ 7 := by
  have hq0 := hq.pos
  have ha : 0 < 1 / q := by positivity
  have hj := (far_int (kr k) (1 / 8) ha a).const_mul (4 / 10 ^ 11)
  have hh := abs_integral_le_integral_abs.trans (setIntegral_mono_on hi.abs hj measurableSet_Ioc fun u hu => by
    have hu0 := ha.trans hu.1
    have b1 := (gS_bounds j ⟨hu0, hu.2.trans h.end_le⟩).1
    have b2 : 2 / u ≤ 4 / u ^ 2 := by
      rw [div_le_div_iff₀ hu0 (by positivity)]
      nlinarith [hu.2, h.end_le, pi_lt_four]
    rw [abs_mul]
    calc _ ≤ 1 / 10 ^ 11 * exp (-(1 / 8) * D (kr k) u ^ 2) * (4 / u ^ 2) :=
            mul_le_mul (sign_bound _ _ hv _ (h.gap_of_peak hq hu)) (b1.trans b2) (abs_nonneg _) (by positivity)
      _ = _ := by ring)
  rw [integral_const_mul] at hh
  linarith [mul_le_mul_of_nonneg_left hh (sqrt_nonneg (N k)), h.peak_tail hq]

theorem Band.corr (h : Band k p d a e) (he : e = 0 ∨ e = 1)
    (v : Fin n → ℝ) (hv : dot v v = 1) (hk : dot (kr k) v = 0) :
    |Ex (fun x => Real.sign (lin (kr k) x) * lin v x) / P k| ≤
      0.36 * d * √(theta k) + 0.0002 + 0.0022 * e := by
  obtain ⟨q, hq⟩ := h.peak_exists
  have hn := h.pos
  have hs := sqrt_pos.mpr hn
  have hq0 := hq.pos
  have ha : 0 < 1 / q := by positivity
  have ha' := ha.trans_le (h.cut hq)
  have hf := Ex_sign_fold k _ h.par (lin v)
  change IntegrableOn (fun u => sQ (kr k) v u * gS (p : ℕ) u) (Set.Ioc 0 (π / 2)) ∧
    Ex (fun x => Real.sign (lin (kr k) x) * lin v x) =
      2 / π * ∫ u in Set.Ioc 0 (π / 2), sQ (kr k) v u * gS (p : ℕ) u at hf
  obtain ⟨hi, hf⟩ := hf
  have i1 := hi.mono_set (Set.Ioc_subset_Ioc_right hq.end_le)
  have i2 := hi.mono_set (Set.Ioc_subset_Ioc ha.le h.end_le)
  have i3 := hi.mono_set (Set.Ioc_subset_Ioc_left (b := π / 2) ha'.le)
  have eu := setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc i2 i3
  rw [Set.Ioc_union_Ioc_eq_Ioc (h.cut hq) h.end_le] at eu
  have eu' := setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc i1
    (hi.mono_set (Set.Ioc_subset_Ioc_left (b := π / 2) ha.le))
  rw [Set.Ioc_union_Ioc_eq_Ioc ha.le hq.end_le] at eu'
  have h1 := h.sign_near hq v hv hk
  have h2 := h.sign_mid hq v hv.le (p : ℕ) i2
  have h3 := (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (sqrt_nonneg _)).trans
    (h.sign v hv)
  set X := ∫ u in Set.Ioc 0 (1 / q), sQ (kr k) v u * gS (p : ℕ) u
  set Y := ∫ u in Set.Ioc (1 / q) a, sQ (kr k) v u * gS (p : ℕ) u
  set Z := ∫ u in Set.Ioc a (π / 2), sQ (kr k) v u * gS (p : ℕ) u
  have hc : k0 = 2 / π * √(π / 2) := by rw [← gm0 hn, gauss_half hn]; ring
  rw [hf, eu', eu, P, z, hc]
  have hroot : 0 < √(π / 2) := by positivity
  rw [show 2 / π * (X + (Y + Z)) / (2 / π * √(π / 2) * (1 / √(N k))) =
      (√(N k) * (X + (Y + Z))) / √(π / 2) by field_simp,
    abs_div, abs_of_pos hroot, div_le_iff₀ hroot, abs_mul, abs_of_pos hs]
  have h4 := mul_le_mul_of_nonneg_left
    ((abs_add_le X (Y + Z)).trans (add_le_add le_rfl (abs_add_le Y Z))) hs.le
  rcases he with rfl | rfl <;> linarith only [h1, h2, h3, h4, root_lo]

end Halfspace.Z
