import Half.ZaContact

/-! # Fourth powers under a small Euclidean perturbation -/

namespace Halfspace.Z
open Real Finset X
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {k : Fin n → ℤ} {e : Fin n} {r ρ U B H : ℝ}

lemma compare_fourth (x y : ℝ) :
    0.98 * y ^ 4 ≤ x ^ 4 + 200 * y ^ 2 * (x - y) ^ 2 := by
  linarith [sq_nonneg ((x - y) * (x + y)), sq_nonneg ((x - y) * y),
    sq_nonneg (y ^ 2 + 100 * y * (x - y))]

lemma perturb_fourth (x y : Fin n → ℝ) (hy : ∀ i, 0 ≤ y i) (hH : ∀ i, y i ≤ H)
    (hs : dot (x - y) (x - y) ≤ ρ ^ 2) :
    0.98 * (∑ i, y i ^ 4) ≤ (∑ i, x i ^ 4) + 200 * H ^ 2 * ρ ^ 2 := by
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (by positivity)))
  rw [dot_self_eq, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => (compare_fourth (x i) (y i)).trans ?_
  simp only [Pi.sub_apply]
  gcongr
  · exact hy i
  · exact hH i

lemma Contact.mass_le (h : Contact a k r ρ) (hb : r ^ 2 * (∑ i, a i ^ 4) ≤ B) :
    N k * (∑ i, a i ^ 4) ≤ 1.001 * B := by
  have hh := mul_le_mul_of_nonneg_right h.norm.2
    (show 0 ≤ ∑ i, a i ^ 4 from sum_nonneg fun _ _ => by positivity)
  linarith

lemma Contact.theta_le (h : Contact a k r ρ) (hb : r ^ 2 * (∑ i, a i ^ 4) ≤ B)
    (hh : ∀ i, kr k i ≤ H * r) {c : ℝ} (hc : 0 ≤ c)
    (hbudget : B + 200 * H ^ 2 * ρ ^ 2 ≤ 0.98 * 0.999 * c) : theta k ≤ c := by
  have hu := perturb_fourth _ _ (fun i => by unfold kr; exact_mod_cast h.nn i) hh h.sq
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum] at hu
  rw [theta, div_le_iff₀ h.npos]
  linarith only [hu, mul_le_mul_of_nonneg_left h.norm.1 hc,
    mul_le_mul_of_nonneg_left hb (sq_nonneg r), mul_le_mul_of_nonneg_right hbudget (sq_nonneg r)]

lemma Contact.theta_ge (h : Contact a k r ρ) (hb : B ≤ r ^ 2 * ∑ i, a i ^ 4)
    (ha : ∀ i, 0 ≤ a i) (hh : ∀ i, a i ≤ H)
    {c : ℝ} (hc : 0 ≤ c) (hbudget : c * 1.001 + 200 * H ^ 2 * ρ ^ 2 ≤ 0.98 * B) :
    c ≤ theta k := by
  have hs : dot (kr k - r • a) (kr k - r • a) ≤ ρ ^ 2 := by
    rw [← neg_sub, show ∀ b : Fin n → ℝ, dot (-b) (-b) = dot b b from fun b => by simp [dot]]
    exact h.sq
  have hu := perturb_fourth _ _ (fun i => mul_nonneg h.pos.le (ha i))
    (fun i => mul_le_mul_of_nonneg_left (hh i) h.pos.le) hs
  simp only [mul_pow, ← mul_sum] at hu
  rw [theta, le_div_iff₀ h.npos]
  linarith only [hu, mul_le_mul_of_nonneg_left h.norm.2 hc,
    mul_le_mul_of_nonneg_left hb (sq_nonneg r), mul_le_mul_of_nonneg_right hbudget (sq_nonneg r)]

lemma scale_fourth {x y c : ℝ} (hh : 0 ≤ x) (hxy : x ≤ c * y)
    (hb : y ^ 2 * (∑ i, a i ^ 4) ≤ B) :
    x ^ 2 * (∑ i, a i ^ 4) ≤ c ^ 2 * B := by
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh hxy 2)
    (show 0 ≤ ∑ i, a i ^ 4 from sum_nonneg fun _ _ => by positivity)).trans ?_
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)

lemma single_fourth (hr : 2950 ≤ r)
    (hb : r ^ 2 * (∑ i, a i ^ 4) ≤ 10.6) (i : Fin n) : a i ≤ 0.034 := by
  have hi := single_le_sum (f := fun i => a i ^ 4) (fun i _ => by positivity) (mem_univ i)
  have hh := (mul_le_mul (pow_le_pow_left₀ (by norm_num) hr 2) hi (by positivity)
    (sq_nonneg r)).trans hb
  by_contra! hn
  linarith [pow_le_pow_left₀ (by norm_num) hn.le 4]

lemma raw_le (hr : 2950 ≤ r) (ha : ∀ i, a i ≤ H)
    (hc : Contact a k r ρ) (i : Fin n) : kr k i ≤ (H + 0.001) * r := by
  linarith [hc.entry i, hc.small, mul_le_mul_of_nonneg_left (ha i) hc.pos.le]

lemma Late.base (h : Late a e U) {t : ℝ} (ht : t ∈ Set.Icc U (1.45 * U))
    (hp : (∑ i, k i) % 2 = 0) (hc : Contact a k (t / π) 0.4) :
    (∃ d, Base k 0 d) ∧ 3.1 ≤ theta k ∧ N k * (∑ i, a i ^ 4) ≤ 16 := by
  set r := t / π
  have hr : 0 < r := hc.pos
  have hu := h.pos
  have hlo : 3.3 ≤ r ^ 2 * ∑ i, a i ^ 4 := by
    unfold r
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact h.high.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le ht.1 2)
      (sum_nonneg fun _ _ => by positivity))
  have hhi : r ^ 2 * (∑ i, a i ^ 4) ≤ 10.6 := by
    unfold r
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have ht0 := hu.trans_le ht.1
    nlinarith [scale_fourth ht0.le ht.2 h.low, pi_gt_d2]
  have ha := single_fourth hc.large hhi
  have hk : ∀ i, kr k i ≤ 0.035 * r := by
    intro i
    linarith [raw_le hc.large ha hc i]
  refine ⟨?_, hc.theta_ge hlo h.nn ha (by norm_num) (by norm_num),
    (hc.mass_le hhi).trans (by norm_num)⟩
  obtain ⟨d, hd, i, hi⟩ := hc.maximum
  refine ⟨d, hc.nn, hp, hc.npos, hc.zle, hd, ⟨i, hi⟩, by linarith [hc.coord i (h.cap i), ha i],
    hc.theta_le hhi hk (by norm_num) (by norm_num), ?_⟩
  rintro u u0 ⟨j, hj⟩
  have h1 : 14 ≤ u * r := by linarith [mul_le_mul_of_nonneg_left (hk j) u0.1]
  have h2 : u * r < U := by
    have he : π * r = t := by unfold r; field_simp
    linarith [mul_le_mul_of_nonneg_right u0.2 hr.le, ht.2]
  have h3 := D_add_vec (kr k) (r • a - kr k) u
  rw [add_sub_cancel, D_smul, abs_of_nonneg u0.1] at h3
  have h4 := mul_le_mul u0.2 hc.size (sqrt_nonneg _) (by positivity)
  linarith [h.sep _ h1 h2, pi_lt_four]

lemma Late.finish (h : Late a e U) (hw : Local) : Target a := by
  obtain ⟨t, ht, k, hp, hd⟩ := h.hit
  have hr : 2950 ≤ t / π := by rw [le_div_iff₀ pi_pos]; linarith [h.large, ht.1, pi_lt_d4]
  rw [scale_err] at hd
  have hs : √(dot ((t / π) • a - kr k) ((t / π) • a - kr k)) ≤ 0.4 := by
    apply le_of_mul_le_mul_left _ pi_pos
    linarith [pi_gt_d2]
  obtain ⟨l, hn, he, hl⟩ := abs_contact h.nn (by linarith) hp hs
  have hc : Contact a l (t / π) 0.4 := ⟨h.unit, hn, hr, by norm_num, hl⟩
  obtain ⟨⟨d, hbase⟩, hlower, hb⟩ := h.base ht he hc
  exact hc.finish (by norm_num) h.free hb (hw.2.2.1 l d hbase hlower)

end
end Halfspace.Z
