import Half.ZbReflect
import Half.ZaTail

/-! # Common range of integration for ordinary and doubled profiles -/

namespace Halfspace.Z
open Real Finset MeasureTheory Filter X
variable {n : ℕ} {k : Fin n → ℤ} {p : Fin 2} {d a e q : ℝ}

/-- The quantity e is zero for a full half-period and one for a doubled profile.
All integral bounds here still contain the factor √(π / 2). -/
structure Band (k : Fin n → ℤ) (p : Fin 2) (d a e : ℝ) : Prop where
  nn : ∀ i, 0 ≤ k i
  par : (∑ i, k i) % 2 = ((p : ℕ) : ℤ)
  pos : 0 < N k
  small : z k ≤ 0.00034
  bound : ∀ i, z k * kr k i ≤ d
  d_le : d ≤ 0.035
  fourth : theta k ≤ 14.4
  end_le : a ≤ π / 2
  start : π / 4 ≤ a
  cut : ∀ {q}, Peak k q → 1 / q ≤ a
  gap : ∀ u ∈ Set.Icc (0 : ℝ) a, (∃ i, 1 ≤ u * kr k i) → 9.5 ≤ D (kr k) u
  plain : √(N k) * (∫ u in Set.Ioc a (π / 2), |psi (kr k) u|) ≤ 0.00024 * e
  shift : ∀ v : Fin n → ℝ, dot v v = 1 →
    √(N k) * (∫ u in Set.Ioc a (π / 2), |slF (kr k) v 0 0 u|) ≤ 0.121 * e
  sign : ∀ v : Fin n → ℝ, dot v v = 1 →
    √(N k) * (∫ u in Set.Ioc a (π / 2), |sQ (kr k) v u * gS (p : ℕ) u|) ≤ 0.00275 * e

lemma Base.band (h : Base k p d) : Band k p d (π / 2) 0 :=
  ⟨h.nn, h.par, h.pos, h.small, h.bound, h.d_le, by linarith [h.fourth],
    le_rfl, by linarith [pi_pos], fun hq => hq.end_le, h.gap, by simp,
    fun _ _ => by simp, fun _ _ => by simp⟩

lemma Double.band (h : Double k d) : Band k 0 d (π / 4) 1 := by
  refine ⟨h.nn, by simpa using h.par, h.pos, by linarith [h.small], h.bound,
    by linarith [h.d_le], h.fourth, by linarith [pi_pos], le_rfl, ?_, ?_,
    by simpa using h.plain_integral, fun v hv => by simpa using h.shift_integral v hv,
    fun v hv => by simpa using h.sign_integral v hv⟩
  · intro q hq
    have hn := h.pos
    have hm : 0 < (twos k).card := by exact_mod_cast (by linarith [h.many] : (0:ℝ) < (twos k).card)
    obtain ⟨i, hi⟩ := card_pos.mp hm
    have hh := hq.bound i
    rw [show kr k i = 2 by simp [kr, (mem_filter.mp hi).2], abs_of_pos (by norm_num : (0:ℝ) < 2)] at hh
    exact (one_div_le_one_div_of_le (by norm_num) hh).trans (by linarith [pi_gt_three])
  · rintro u hu ⟨i, hi⟩
    have he : 38 ≤ u * √(N k) := by linarith [mul_le_mul_of_nonneg_left (h.entry i) hu.1]
    have hs := pow_le_pow_left₀ (by norm_num) he 2
    rw [mul_pow, sq_sqrt h.pos.le] at hs
    have hh : 0.14 * (u ^ 2 * N k) ≤ D (kr k) u ^ 2 := by
      rw [D_sq]
      refine (h.two_sum u).trans (le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (subset_univ (twos k)) (fun _ _ _ => sq_nonneg _)))
      refine sum_le_sum fun j hj => ?_
      rw [show kr k j = 2 by simp [kr, (mem_filter.mp hj).2], mul_comm u,
        dpi_eq (by rw [abs_of_nonneg (by linarith [hu.1] : 0 ≤ 2 * u)]; linarith [hu.2]), sq_abs]
    nlinarith [zero_le_D (kr k) u]

lemma Band.peak_exists (h : Band k p d a e) : ∃ q, Peak k q := by
  have hne : (univ : Finset (Fin n)).Nonempty := by
    by_contra! h0
    have hN := h.pos
    simp [N, h0] at hN
  obtain ⟨j, -, hj⟩ := exists_max_image univ (kr k) hne
  have hi (i) : 0 ≤ kr k i := by unfold kr; exact_mod_cast h.nn i
  have h1 : 1 ≤ kr k j := by
    by_contra! h0
    have hh : k j < 1 := by unfold kr at h0; exact_mod_cast h0
    have he (i) : kr k i = 0 := by
      have h2 : k i ≤ k j := by unfold kr at hj; exact_mod_cast hj i (mem_univ i)
      have := h.nn i
      have h3 : k i = 0 := by omega
      simp [kr, h3]
    have hN := h.pos
    simp [N, he] at hN
  exact ⟨_, h1, fun i => by rw [abs_of_nonneg (hi i)]; exact hj i (mem_univ i), j, rfl⟩

lemma Band.gap_of_peak (hq : Peak k q) (h : Band k p d a e) {u : ℝ} (hu : u ∈ Set.Ioc (1 / q) a) :
    9.5 ≤ D (kr k) u := by
  obtain ⟨i, hi⟩ := hq.att
  have h0 := hq.pos
  refine h.gap u ⟨(by positivity : 0 ≤ 1 / q).trans hu.1.le, hu.2⟩ ⟨i, ?_⟩
  rw [hi]
  exact (div_le_iff₀ h0).mp hu.1.le

lemma Band.scaled (hq : Peak k q) (h : Band k p d a e) : z k * q ≤ d := by
  obtain ⟨i, hi⟩ := hq.att
  rw [← hi]
  exact h.bound i

lemma Band.ratio (hq : Peak k q) (h : Band k p d a e) : q ^ 2 / N k ≤ 0.035 ^ 2 := by
  have hp := h.pos
  have h0 := hq.pos
  have ht := (h.scaled hq).trans h.d_le
  rw [z] at ht
  have hu := pow_le_pow_left₀ (by positivity) ht 2
  rwa [mul_pow, div_pow, sq_sqrt hp.le, one_pow, one_div, inv_mul_eq_div] at hu

lemma Band.inv (h : Band k p d a e) : 1 / N k ≤ 0.00034 ^ 2 := by
  have hp := h.pos
  have hh := h.small
  unfold z at hh
  have h2 := pow_le_pow_left₀ (by positivity) hh 2
  rw [div_pow, sq_sqrt hp.le, one_pow] at h2
  linarith

lemma Band.four (h : Band k p d a e) : (∑ i, kr k i ^ 4) ≤ 14.4 * N k :=
  (div_le_iff₀ h.pos).mp h.fourth

lemma Band.theta_pos (h : Band k p d a e) : 0 < theta k := by
  obtain ⟨q, hq⟩ := peak_exists h
  have hq0 := hq.pos
  exact div_pos ((by positivity : 0 < q ^ 4).trans_le hq.four) h.pos

lemma Band.peak_tail (hq : Peak k q) (h : Band k p d a e) :
    √(N k) * (∫ u in Set.Ioc (1 / q) a, exp (-(1 / 8) * D (kr k) u ^ 2) / u ^ 2) ≤ 1300 := by
  have hp := h.pos
  have hs := sqrt_pos.mpr hp
  have hz : 0 < z k := by unfold z; positivity
  have hq0 := hq.pos
  have ha : ∑ i, (z k • kr k) i ^ 2 = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
    change z k ^ 2 * N k = 1
    rw [z, div_pow, sq_sqrt hp.le]; field_simp
  have hd (i) : |(z k • kr k) i| ≤ z k * q := by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hz]
    exact mul_le_mul_of_nonneg_left (hq.bound i) hz.le
  have h4 : (z k * q) ^ 4 ≤ ∑ i, (z k • kr k) i ^ 4 := by
    obtain ⟨i, hi⟩ := hq.att
    rw [← hi]
    exact single_le_sum (f := fun j => (z k • kr k) j ^ 4) (fun _ _ => by positivity) (mem_univ i)
  have h2 : ∑ i, (z k • kr k) i ^ 4 ≤ (z k * q) ^ 2 := by
    obtain ⟨A, -, -, ⟨i, hi⟩, -, hh⟩ := exists_max _ ha
    rw [← hi] at hh
    exact hh.trans (pow_le_pow_left₀ (abs_nonneg _) (hd i) 2)
  have hc : √(π / (1 / 8)) ≤ 5.1 := by rw [sqrt_le_left (by norm_num)]; linarith [pi_lt_d2]
  have h1 := (Z.tail_eighth _ ha (by positivity) hd h4 h2).trans
    (mul_le_mul_of_nonneg_right (show 2048 * (z k * q) + 3 * √(π / (1 / 8)) ≤ 90 by
      linarith [h.scaled hq, h.d_le]) (by positivity))
  have ht := integral_comp_mul_right_Ioi (fun u => exp (-(1 / 8) * D (kr k) u ^ 2) / u ^ 2)
    (1 / (z k * q)) hz
  rw [show 1 / (z k * q) * z k = 1 / q by field_simp, smul_eq_mul] at ht
  have he (u : ℝ) : exp (-(1 / 8) * D (z k • kr k) u ^ 2) / u ^ 2 =
      z k ^ 2 * (exp (-(1 / 8) * D (kr k) (u * z k) ^ 2) / (u * z k) ^ 2) := by
    rw [D_smul, mul_pow]
    by_cases hu : u = 0
    · simp [hu]
    · field_simp
  simp only [he] at h1
  rw [integral_const_mul, ht] at h1
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum] at h1
  have hii := tail_integrable (kr k) (show (0 : ℝ) ≤ 1 / 8 by norm_num) (show 0 < 1 / q by positivity)
  have hm := setIntegral_mono_set hii (Eventually.of_forall fun u => by positivity)
    (Eventually.of_forall (show Set.Ioc (1 / q) a ⊆ Set.Ioi (1 / q) from Set.Ioc_subset_Ioi_self))
  refine (mul_le_mul_of_nonneg_left hm hs.le).trans ?_
  have hf := h.four
  set I := ∫ u in Set.Ioi (1 / q), exp (-(1 / 8) * D (kr k) u ^ 2) / u ^ 2
  change z k ^ 2 * ((z k)⁻¹ * I) ≤ 90 * (z k ^ 4 * ∑ i, kr k i ^ 4) at h1
  rw [z] at h1
  field_simp at h1
  apply le_of_mul_le_mul_right _ hp
  rw [← sq_sqrt hp.le] at hf
  change √(N k) * I * N k ≤ 1300 * N k
  have hf' : (∑ i, kr k i ^ 4) ≤ (1300 / 90) * √(N k) ^ 2 := by linarith [sq_nonneg (√(N k))]
  linear_combination h1 + 90 * hf' + (√(N k) * I - 1300) * (-(sq_sqrt hp.le))

lemma Band.peak_half (hq : Peak k q) (h : Band k p d a e) :
    √(N k) * (∫ u in Set.Ioc (1 / q) a, exp (-(1 / 2) * D (kr k) u ^ 2) / u ^ 2) ≤
      2 / 10 ^ 11 := by
  have hq0 := hq.pos
  have ha : 0 < 1 / q := by positivity
  have hi := far_int (kr k) (1 / 2) ha a
  have hj := (far_int (kr k) (1 / 8) ha a).const_mul (1 / 10 ^ 14)
  have hm := setIntegral_mono_on hi hj measurableSet_Ioc fun u hu => by
    have hg := h.gap_of_peak hq hu
    have he : exp (-(3 / 8) * D (kr k) u ^ 2) ≤ 1 / 10 ^ 14 :=
      (exp_small 33 (by push_cast; nlinarith)).trans (by norm_num)
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right (le_trans ?_ (mul_le_mul_of_nonneg_right he (exp_pos _).le)) (sq_nonneg _)
    rw [← exp_add]
    exact le_of_eq (by congr 1; ring)
  rw [integral_const_mul] at hm
  have hu := mul_le_mul_of_nonneg_left hm (sqrt_nonneg (N k))
  linarith [h.peak_tail hq]

lemma Band.conc_mid (hq : Peak k q) (h : Band k p d a e) (φ : ℝ → ℝ)
    (hi : IntegrableOn (fun u => psi (kr k) u * φ u) (Set.Ioc 0 (π / 2)))
    (hb : ∀ u ∈ Set.Ioc 0 (π / 2), |φ u| ≤ 10) :
    √(N k) * |∫ u in Set.Ioc (1 / q) a, psi (kr k) u * φ u| ≤ 8 / 10 ^ 10 := by
  have hq0 := hq.pos
  have ha : 0 < 1 / q := by positivity
  have hi' := hi.mono_set (Set.Ioc_subset_Ioc ha.le h.end_le)
  have hj := (far_int (kr k) (1 / 2) ha a).const_mul 40
  have hh := abs_integral_le_integral_abs.trans (setIntegral_mono_on hi'.abs hj measurableSet_Ioc fun u hu => by
    have hu0 := ha.trans hu.1
    have hu2 : u ^ 2 ≤ 4 := by nlinarith [hu.2, h.end_le, pi_lt_four]
    rw [abs_mul, mul_div_assoc', le_div_iff₀ (by positivity)]
    calc _ ≤ exp (-(1 / 2) * D (kr k) u ^ 2) * 10 * 4 := by
            gcongr
            · exact psi_le _ _
            · exact hb _ ⟨hu0, hu.2.trans h.end_le⟩
      _ = _ := by ring)
  rw [integral_const_mul] at hh
  linarith [mul_le_mul_of_nonneg_left hh (sqrt_nonneg (N k)), h.peak_half hq]

lemma Band.conc_far (hq : Peak k q) (h : Band k p d a e) (φ : ℝ → ℝ)
    (hi : IntegrableOn (fun u => psi (kr k) u * φ u) (Set.Ioc 0 (π / 2)))
    (hb : ∀ u ∈ Set.Ioc 0 (π / 2), |φ u| ≤ 8) :
    √(N k) * |∫ u in Set.Ioc (1 / q) (π / 2), psi (kr k) u * φ u| ≤
      8 / 10 ^ 10 + 0.00192 * e := by
  have hq0 := hq.pos
  have ha : 0 < 1 / q := by positivity
  have ha' := ha.trans_le (h.cut hq)
  have hi' := hi.mono_set (Set.Ioc_subset_Ioc_left (b := π / 2) ha'.le)
  have hj := ((psi_cont (kr k)).abs.integrableOn_Ioc (a := a) (b := π / 2) (μ := volume)).const_mul 8
  have hh := abs_integral_le_integral_abs.trans (setIntegral_mono_on hi'.abs hj measurableSet_Ioc fun u hu => by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hb _ ⟨ha'.trans hu.1, hu.2⟩) (abs_nonneg _))
  rw [integral_const_mul] at hh
  have he := setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hi.mono_set (Set.Ioc_subset_Ioc ha.le h.end_le)) hi'
  rw [Set.Ioc_union_Ioc_eq_Ioc (h.cut hq) h.end_le] at he
  rw [he]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (sqrt_nonneg _)).trans ?_
  linarith [h.conc_mid hq φ hi (fun u hu => (hb u hu).trans (by norm_num)),
    mul_le_mul_of_nonneg_left hh (sqrt_nonneg (N k)), h.plain]

lemma Band.radial_far (hq : Peak k q) (h : Band k p d a e) :
    -(2 / 10 ^ 11 + 0.0004 * e) ≤ √(N k) * ∫ u in Set.Ioc (1 / q) (π / 2),
      (exp (-(N k / 2) * u ^ 2) - psi (kr k) u) / u ^ 2 := by
  have hq0 := hq.pos
  have ha : 0 < 1 / q := by positivity
  have ha' := ha.trans_le (h.cut hq)
  have hi := diff_int (kr k) h.pos
  have hi' := hi.mono_set (show Set.Ioc a (π / 2) ⊆ Set.Ioi 0 from fun u hu => ha'.trans hu.1)
  have hj := ((psi_cont (kr k)).abs.integrableOn_Ioc (a := a) (b := π / 2) (μ := volume)).const_mul (-1.65)
  have hh := setIntegral_mono_on hj hi' measurableSet_Ioc fun u hu => by
    have hp : 0.78 ≤ u := by linarith [h.start, hu.1, pi_gt_d2]
    have hu0 : 0 < u := by linarith
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hp 2)
      (abs_nonneg (psi (kr k) u)), le_abs_self (psi (kr k) u), abs_nonneg (psi (kr k) u),
      exp_pos (-(N k / 2) * u ^ 2)]
  rw [integral_const_mul] at hh
  have he := setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hi.mono_set fun u (hu : u ∈ Set.Ioc (1 / q) a) => ha.trans hu.1) hi'
  rw [Set.Ioc_union_Ioc_eq_Ioc (h.cut hq) h.end_le] at he
  rw [he]
  have hb := mul_le_mul_of_nonneg_left (far_part (kr k) h.pos ha a) (sqrt_nonneg (N k))
  have h0 := mul_nonneg (sqrt_nonneg (N k)) (show 0 ≤ ∫ u in Set.Ioc a (π / 2), |psi (kr k) u|
    from integral_nonneg fun _ => abs_nonneg _)
  linarith [h.peak_half hq, mul_le_mul_of_nonneg_left hh (sqrt_nonneg (N k)), h.plain]

end Halfspace.Z
