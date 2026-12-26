import Half.ZcAlign

/-! # Closing the four profile implications -/

namespace Halfspace.Z
open Real Finset X
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {d r t e f : ℝ} {v u w b y : Fin n → ℝ}

/-- The centered indicator has amplitude one. Its error controls each
of the two complementary pieces with a factor of one half. -/
lemma Transfers.split (h : Transfers k e f) (hu : IsPair u) :
    |E k 0 (fun _ => 1) - 2 * E k 0 (pairZero u)| ≤ e := by
  obtain ⟨A,ha,hs⟩ := Halfspace.pair_support hu
  have hm : Mask A (fun x => 1 - 2 * pairZero u x) := by
    refine ⟨fun x y he => by rw [pairZero,pairZero,lin_dep hs he],fun x => ?_⟩
    unfold pairZero; split <;> norm_num
  have he : Ex (fun x => 1 - 2 * pairZero u x) = 0 := by
    have he' (x : Cube n) : 1 - 2 * pairZero u x = lin u x ^ 2 / 2 - 1 := by
      unfold pairZero
      rcases pair_vals hu x with h | h | h <;> norm_num [h]
    rw [Ex_congr he', Ex_sub, Ex_div, Ex_sq, hu.dot_self, Ex_const]
    norm_num
  have ht := h.one hm ha
  rw [he,sub_zero,E_sub,E_mul] at ht
  exact ht

lemma Transfers.signed (h : Transfers k e f) (hu : IsPair u)
    (hy : dot y y = 1) (hk : dot (kr k) y = 0) (ho : dot y u = 0) :
    -f ≤ E k 0 (fun x => pairSign u x * lin y x) := by
  obtain ⟨A,ha,hs⟩ := Halfspace.pair_support hu
  have hm : Mask A (pairSign u) := by
    refine ⟨fun x y he => by rw [pairSign,pairSign,lin_dep hs he],fun x => ?_⟩
    unfold pairSign
    rcases pair_vals hu x with h | h | h <;> norm_num [h]
  have he : Ex (fun x => pairSign u x * lin y x) = 0 := by
    simp only [pairSign,div_mul_eq_mul_div,Ex_div,Ex_lin_mul,dot_comm u y,ho,zero_div]
  have ht := h.linTest hm ha y hy hk
  rw [he,sub_zero] at ht
  exact (abs_le.mp ht).1

lemma Transfers.absolute (h : Transfers k e f) (hu : IsPair u)
    (hy : dot y y = 1) (hk : dot (kr k) y = 0) (ho : dot y u = 0) :
    0.35 - f ≤ E k 0 (fun x => pairZero u x * |lin y x|) := by
  obtain ⟨A,ha,hs⟩ := Halfspace.pair_support hu
  have hm : Mask A (pairZero u) := by
    refine ⟨fun x y he => by rw [pairZero,pairZero,lin_dep hs he],fun x => ?_⟩
    unfold pairZero; split <;> norm_num
  have he : 0.35 ≤ Ex (fun x => pairZero u x * |lin y x|) := by
    have hh : (0.35:ℝ) ≤ 1 / (2 * √2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    exact (hh.trans (pair_lower u hu y hy ho)).trans (Ex_congr fun x => mul_comm _ _).le
  linarith only [he,(abs_le.mp (h.absTest hm ha y hy hk)).1]

lemma Projection.residual_ne (q : Projection k v u w b t)
    (hc : Facts k 0 d) (h : Transfers k e f) (he : e < 0.06)
    (hf : ∀ x, lin (kr k + r • v) x ≠ 0) : b ≠ 0 := by
  intro h0
  obtain ⟨α,_,hw⟩ := q.shift
  have hm : 0 < E k 0 (pairZero u) := by
    linarith only [hc.mass rfl,(abs_le.mp (h.split q.pair)).2,he]
  have hz (x : Cube n) : pairZero u x * level k 0 x = 0 := by
    simp only [pairZero,level,Int.cast_zero]
    split_ifs with hu hk
    · have hx := hf x
      rw [q.decomp,h0,add_zero,lin_add,lin_smul,lin_smul,hw,lin_sub,lin_smul,hu,hk] at hx
      simp at hx
    all_goals simp
  simp only [E,hz,Ex_const,zero_div,lt_self_iff_false] at hm

lemma Projection.first (q : Projection k v u w b t)
    (hb : Base k 0 d) (hc : Facts k 0 d) (h : Transfers k e f) :
    moment k (kr k) - 0.71 * corrCost d √(theta k) + (0.9999-e)/2 ≤
      moment k (center k w) := by
  have hw : w ≠ 0 := by
    intro h0
    have hh := q.norm.1
    rw [h0,dot_zero_left] at hh
    norm_num at hh
  have hp : 0 ≤ corrCost d √(theta k) := by
    have := hb.d_nn
    unfold corrCost; positivity
  have hs := hc.signed_ge (hat_self hw) (by rw [hat,dot_smul_right,q.orth,mul_zero])
  have hh : signed k (kr k) w = √(dot w w) * signed k (kr k) (hat w) := by
    unfold signed
    rw [← mul_div_assoc,← Ex_mul_left]
    congr 1
    exact Ex_congr fun x => by rw [lin_hat w x]; ring
  have ht : √(dot w w) ≤ 1.42 := sqrt_le_iff.mpr ⟨by norm_num, by linarith only [q.norm.2]⟩
  rw [q.center_moment hb,hh]
  linarith only [mul_le_mul_of_nonneg_left hs (sqrt_nonneg (dot w w)),
    mul_le_mul_of_nonneg_right ht hp,hc.mass rfl,(abs_le.mp (h.split q.pair)).1]

lemma Projection.second (q : Projection k v u w b t)
    (hb : Base k 0 d) (hc : Facts k 0 d) (h : Transfers k e f)
    (hy : dot y y = 1) (hk : dot (kr k) y = 0) (ho : dot y u = 0) :
    0.35 - corrCost d √(theta k) - 2*f ≤
      signed k (center k w) y + massAbs k (center k w) y := by
  rw [q.center_signed hb, q.center_mass hb]
  linarith only [hc.signed_ge hy hk,h.signed q.pair hy hk ho,h.absolute q.pair hy hk ho]

lemma Projection.transverse (q : Projection k v u w b t)
    (hb : Base k 0 d) (hc : Facts k 0 d) (h : Transfers k e f) (he : e < 0.06)
    (hr : 0 < r) (hr' : r ≤ 0.821) (hf : ∀ x, lin (kr k + r • v) x ≠ 0) :
    gain (theta k - 1) (corrCost d √(theta k)) e f ≤
      N k * (W (kr k + r • v) / k0^2 - 1) := by
  have hn := q.residual_ne hc h he hf
  have hy := hat_self hn
  have hk : dot (kr k) (hat b) = 0 := by rw [hat,dot_smul_right,q.perp,mul_zero]
  have ho : dot (hat b) u = 0 := by rw [hat_dot,q.perpU,mul_zero]
  have ho' : dot (center k w) (hat b) = 0 := by
    rw [center,dot_add_left,hk,dot_smul_left,hat,dot_smul_right,q.perpW]; ring
  have hl (x : Cube n) : lin (kr k + r • v) x =
      lin (kr k) x + r*t*lin w x + (r*√(dot b b)) * lin (hat b) x := by
    rw [lin_add,lin_smul,q.decomp,lin_add,lin_smul,lin_hat b x]; ring
  have ht : r * √(dot b b) ≤ 0.2 * (0.6*r) := by
    linarith only [mul_le_mul_of_nonneg_left q.small.le hr.le,hr]
  have hw := support_test hb.pos hy ho' (mul_pos hr (hat_pos hn)) (by norm_num : (0:ℝ) < 0.2)
    ht (fun x => (q.align hb hr hr' x).1) hf hl
  have hm : N k + theta k / 12 - 1/3 - 0.0001 ≤ moment k (kr k) := hc.first
  unfold gain
  linarith only [hw,hm,q.first hb hc h,q.second hb hc h hy hk ho,q.center_norm]

lemma even_inner (h : Inner k 0 d) (f : Facts k 0 d) : Win k 0.821 := by
  intro b ho hb hf
  have hn := nonzero_of_mass (lt_of_lt_of_le (by norm_num) (f.mass rfl)) hf
  obtain ⟨r,v,hr,he,hv,hk,eq⟩ := normalize_perturbation hn ho
  rw [← he] at hb
  rw [eq] at hf ⊢
  by_contra! hl
  have red := reduce_inner h hv hk (necessary h f hv hk hr hb hf hl)
  obtain ⟨u,hu,hq,hs⟩ := pair_close hv red.mean
  obtain ⟨w,b',t,q⟩ := project h red.small hv hk hu hq hs
  obtain ⟨e,g,ht,he',-,hg⟩ := red.bounds
  linarith only [hl,hg,q.transverse h.toBase f ht he' hr hb hf]

theorem close
    (baseFacts : ∀ {n : ℕ} (k : Fin n → ℤ) p d, Base k p d → Facts k p d)
    (doubleFacts : ∀ {n : ℕ} (k : Fin n → ℤ) d, Double k d → DoubleFacts k) :
    Local :=
  ⟨fun k d h => even_inner h (baseFacts k 0 d h.toBase),
   fun k d h => odd_inner h (baseFacts k 1 d h.toBase),
   fun k d h => even_late h (baseFacts k 0 d h),
   fun k d h => doubled h (doubleFacts k d h)⟩

end
end Halfspace.Z
