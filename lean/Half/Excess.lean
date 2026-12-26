import Half.Rounding
import Half.Lattice
import Half.FirstMoment
import Half.SignLin
import Half.Slices

/-! # The excess in terms of rounding errors -/

namespace Halfspace

open Real Filter Finset Topology

/-! ## Pointwise -/

theorem sum_hit_le (T : Finset ℕ) (K c : ℝ) (hc : 0 ≤ c) : ∑ j ∈ T, (if K = (j : ℝ) then c else 0) ≤ c := by
  by_cases h : ∃ j ∈ T, K = (j : ℝ)
  · obtain ⟨j, hj, e⟩ := h
    rw [sum_eq_single_of_mem j hj fun i _ hi => ite_eq_right fun h => hi (by exact_mod_cast (e ▸ h).symm), ite_eq_left e]
  · push Not at h
    rw [sum_eq_zero fun j hj => ite_eq_right (h j hj)]; exact hc

/-- The terms from the slices `K = ± j`. -/
noncomputable def rest (T : Finset ℕ) (K y : ℝ) : ℝ :=
  ∑ j ∈ T, 2 * (max (-y - j) 0 * (if K = (j : ℝ) then 1 else 0) + max (y - j) 0 * (if K = -(j : ℝ) then 1 else 0))

theorem rest_nonneg (T : Finset ℕ) (K y : ℝ) : 0 ≤ rest T K y := sum_nonneg fun j _ => by
  have h1 : (0 : ℝ) ≤ if K = (j : ℝ) then 1 else 0 := by split_ifs <;> norm_num
  have h2 : (0 : ℝ) ≤ if K = -(j : ℝ) then 1 else 0 := by split_ifs <;> norm_num
  positivity

theorem abs_add_ge (T : Finset ℕ) (hT : ∀ j ∈ T, 1 ≤ j) (K y : ℝ) :
    |K| + Real.sign K * y + |y| * (if K = 0 then 1 else 0) + rest T K y ≤ |K + y| := by
  have two : ∀ a : ℝ, |a| = a + 2 * max (-a) 0 := fun a => by
    rcases le_total 0 a with h | h
    · rw [abs_of_nonneg h, max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos h, max_eq_left (by linarith)]; ring
  have hj0 : ∀ j ∈ T, (1 : ℝ) ≤ j := fun j hj => by exact_mod_cast hT j hj
  rcases lt_trichotomy K 0 with h | h | h
  · have h1 : rest T K y ≤ 2 * max (y + K) 0 := by
      refine le_trans (sum_le_sum fun j hj => ?_) (sum_hit_le T (-K) (2 * max (y + K) 0) (by positivity))
      rw [ite_eq_right (show ¬K = (j : ℝ) by linarith [hj0 j hj])]
      by_cases h2 : K = -(j : ℝ)
      · rw [ite_eq_left h2, ite_eq_left (by linarith), h2]; simp [sub_eq_add_neg]
      · rw [ite_eq_right h2, ite_eq_right fun h3 => h2 (by linarith)]; simp
    have h3 := two (-(K + y))
    rw [abs_neg, neg_neg, add_comm K y] at h3
    rw [Real.sign_of_neg h, abs_of_neg h, ite_eq_right h.ne, add_comm K y, h3]; linarith
  · subst h
    have h1 : rest T 0 y = 0 := sum_eq_zero fun j hj => by
      rw [ite_eq_right (show ¬(0 : ℝ) = (j : ℝ) by linarith [hj0 j hj]), ite_eq_right (show ¬(0 : ℝ) = -(j : ℝ) by linarith [hj0 j hj])]; ring
    simp [h1]
  · have h1 : rest T K y ≤ 2 * max (-y - K) 0 := by
      refine le_trans (sum_le_sum fun j hj => ?_) (sum_hit_le T K (2 * max (-y - K) 0) (by positivity))
      rw [ite_eq_right (show ¬K = -(j : ℝ) by linarith [hj0 j hj])]
      by_cases h2 : K = (j : ℝ)
      · rw [ite_eq_left h2, ite_eq_left h2, h2]; simp
      · rw [ite_eq_right h2, ite_eq_right h2]; simp
    have h3 := two (K + y)
    rw [show -(K + y) = -y - K by ring] at h3
    rw [Real.sign_of_pos h, abs_of_pos h, ite_eq_right h.ne', h3]; linarith

theorem Ex_abs_le {n : ℕ} (w : Fin n → ℝ) : Ex (fun x => |lin w x|) ≤ √(dot w w) := by
  refine le_sqrt_of_sq_le ?_
  have := Ex_cs (fun x => |lin w x|) fun _ => 1
  simp only [mul_one, sq_abs, one_pow, Ex_const, Ex_sq] at this
  exact this

variable {n : ℕ → ℕ}

/-! ## The slices -/

theorem Lat.slice_max (L : Lat n) (w : ∀ m, Fin (n m) → ℝ) (S : ℝ) (hS : ∀ m, dot (w m) (w m) ≤ S)
    (ho : Tendsto (fun m => dot (w m) (L.kr m) / √(L.N m)) atTop (𝓝 0)) (j : ℤ) (hj : j % 2 = ((L.p : ℕ) : ℤ)) (c : ℝ) :
    ∀ ε > 0, ∀ᶠ m in atTop, |√(L.N m) * Ex (fun x => max (lin (w m) x - c) 0 * (if lin (L.kr m) x = j then 1 else 0))
      - k0 * Ex (fun x => max (lin (w m) x - c) 0)| ≤ ε := by
  intro ε hε
  have S0 : 0 ≤ S := (dot_self_nonneg (w 0)).trans (hS 0)
  set s := S + 1 with hs
  have s0 : 0 < s := by linarith
  have hv : ∀ m, dot (s⁻¹ • w m) (s⁻¹ • w m) ≤ 1 := fun m => by
    rw [dot_smul_left, dot_smul_right, ← mul_assoc, ← sq, inv_pow, ← div_eq_inv_mul, div_le_one (by positivity)]
    exact (hS m).trans (by nlinarith)
  have ho' : Tendsto (fun m => dot (s⁻¹ • w m) (L.kr m) / √(L.N m)) atTop (𝓝 0) := by
    have := ho.const_mul s⁻¹
    rw [mul_zero] at this
    refine this.congr fun m => ?_
    rw [dot_smul_left]; ring
  have hj' : Tendsto (fun m => ((j : ℤ) : ℝ) / √(L.N m)) atTop (𝓝 0) := (tendsto_sqrt_atTop.comp L.N_top).const_div_atTop _
  have h1 := L.slice (fun m => s⁻¹ • w m) hv ho' (fun _ => j) (fun _ => hj) hj' (fun _ => -c / s) |-c / s| (fun _ => le_rfl)
    (fun y => |y|) (Or.inl rfl) (ε / s) (by positivity)
  have h2 := L.slice (fun m => s⁻¹ • w m) hv ho' (fun _ => j) (fun _ => hj) hj' (fun _ => -c / s) |-c / s| (fun _ => le_rfl)
    id (Or.inr (Or.inr rfl)) (ε / s) (by positivity)
  filter_upwards [h1, h2] with m h1 h2
  have e : ∀ x, max (lin (w m) x - c) 0 = s / 2 * (|lin (s⁻¹ • w m) x + -c / s| + id (lin (s⁻¹ • w m) x + -c / s)) := fun x => by
    have e1 : lin (w m) x - c = s * (lin (s⁻¹ • w m) x + -c / s) := by rw [lin_smul]; field_simp; ring
    rw [e1]
    generalize lin (s⁻¹ • w m) x + -c / s = y
    simp only [id]
    rcases le_total 0 y with h | h
    · rw [max_eq_left (by positivity), abs_of_nonneg h]; ring
    · rw [max_eq_right (by nlinarith), abs_of_nonpos h]; ring
  simp only [e, mul_assoc, add_mul, Ex_mul_left, Ex_add] at h1 h2 ⊢
  set a := Ex fun x => |lin (s⁻¹ • w m) x + -c / s| * (if lin (L.kr m) x = (j : ℝ) then 1 else 0)
  set b := Ex fun x => id (lin (s⁻¹ • w m) x + -c / s) * (if lin (L.kr m) x = (j : ℝ) then 1 else 0)
  set a' := Ex fun x => |lin (s⁻¹ • w m) x + -c / s|
  set b' := Ex fun x => id (lin (s⁻¹ • w m) x + -c / s)
  have e2 : √(L.N m) * (s / 2 * (a + b)) - k0 * (s / 2 * (a' + b')) = s / 2 * ((√(L.N m) * a - k0 * a') + (√(L.N m) * b - k0 * b')) := by ring
  rw [e2, abs_mul, abs_of_pos (by positivity)]
  calc _ ≤ s / 2 * (ε / s + ε / s) := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 h2)) (by positivity)
    _ = ε := by field_simp; norm_num

/-- The positive integers up to `l` with the parity of `p`. -/
def Tl (p : Fin 2) (l : ℕ) : Finset ℕ := (Icc 1 l).filter (fun j => j % 2 = (p : ℕ))

theorem one_le_Tl {p : Fin 2} {l j : ℕ} (h : j ∈ Tl p l) : 1 ≤ j := (mem_Icc.1 (mem_filter.1 h).1).1

theorem Lat.rest_lower (L : Lat n) (w : ∀ m, Fin (n m) → ℝ) (S : ℝ) (hS : ∀ m, dot (w m) (w m) ≤ S)
    (ho : Tendsto (fun m => dot (w m) (L.kr m) / √(L.N m)) atTop (𝓝 0)) : ∀ ε > 0, ∃ l : ℕ, ∀ᶠ m in atTop,
    k0 * (Ex (fun x => H L.p (lin (w m) x)) - (if L.p = 0 then Ex (fun x => |lin (w m) x|) else 0)) - ε
      ≤ √(L.N m) * Ex fun x => rest (Tl L.p l) (lin (L.kr m) x) (lin (w m) x) := by
  intro ε hε
  have S0 : 0 ≤ S := (dot_self_nonneg (w 0)).trans (hS 0)
  have kp := k0_pos
  -- the cut
  obtain ⟨l, hl⟩ := exists_nat_ge (max 1 (6 * k0 * S ^ 2 / ε))
  have l1 : (1 : ℝ) ≤ l := (le_max_left _ _).trans hl
  have l2 : 6 * k0 * S ^ 2 ≤ l * ε := by rw [← div_le_iff₀ hε]; exact (le_max_right _ _).trans hl
  refine ⟨l, ?_⟩
  set e := ε / (8 * l) with he
  have e0 : 0 < e := by positivity
  have hneg : Tendsto (fun m => dot (-w m) (L.kr m) / √(L.N m)) atTop (𝓝 0) := by
    have := ho.neg
    rw [neg_zero] at this
    refine this.congr fun m => ?_
    rw [← neg_one_smul ℝ (w m), dot_smul_left]; ring
  have hSn : ∀ m, dot (-w m) (-w m) ≤ S := fun m => by
    rw [← neg_one_smul ℝ (w m), dot_smul_left, dot_smul_right]; linarith [hS m]
  have hall : ∀ᶠ m in atTop, ∀ j ∈ Tl L.p l,
      |√(L.N m) * Ex (fun x => max (-lin (w m) x - j) 0 * (if lin (L.kr m) x = (j : ℝ) then 1 else 0)) - k0 * Ex (fun x => max (-lin (w m) x - j) 0)| ≤ e ∧
      |√(L.N m) * Ex (fun x => max (lin (w m) x - j) 0 * (if lin (L.kr m) x = -(j : ℝ) then 1 else 0)) - k0 * Ex (fun x => max (lin (w m) x - j) 0)| ≤ e := by
    refine (Filter.eventually_all_finset _).2 fun j hj => ?_
    have hp : j % 2 = (L.p : ℕ) := (mem_filter.1 hj).2
    have h1 := L.slice_max (fun m => -w m) S hSn hneg (j : ℤ) (by omega) j e e0
    have h2 := L.slice_max w S hS ho (-(j : ℤ)) (by omega) j e e0
    have ln : ∀ m x, lin (-w m) x = -lin (w m) x := fun m x => by rw [← neg_one_smul ℝ (w m), lin_smul]; ring
    filter_upwards [h1, h2] with m h1 h2
    simp only [ln] at h1
    push_cast at h1 h2
    exact ⟨h1, h2⟩
  filter_upwards [hall] with m hm
  have e1 : √(L.N m) * Ex (fun x => rest (Tl L.p l) (lin (L.kr m) x) (lin (w m) x)) = ∑ j ∈ Tl L.p l,
      2 * (√(L.N m) * Ex (fun x => max (-lin (w m) x - j) 0 * (if lin (L.kr m) x = (j : ℝ) then 1 else 0))
        + √(L.N m) * Ex (fun x => max (lin (w m) x - j) 0 * (if lin (L.kr m) x = -(j : ℝ) then 1 else 0))) := by
    unfold rest
    rw [Ex_sum, mul_sum]; refine sum_congr rfl fun j _ => ?_
    rw [Ex_mul_left, Ex_add]; ring
  have h1 : ∑ j ∈ Tl L.p l, (k0 * Ex (fun x => 2 * max (|lin (w m) x| - j) 0) - 4 * e) ≤ √(L.N m) * Ex (fun x => rest (Tl L.p l) (lin (L.kr m) x) (lin (w m) x)) := by
    rw [e1]
    refine sum_le_sum fun j hj => ?_
    obtain ⟨a1, a2⟩ := hm j hj
    have h2 : Ex (fun x => 2 * max (|lin (w m) x| - j) 0) ≤ 2 * (Ex (fun x => max (-lin (w m) x - j) 0) + Ex (fun x => max (lin (w m) x - j) 0)) := by
      rw [← Ex_add, ← Ex_mul_left]
      refine Ex_mono fun x => ?_
      rcases abs_choice (lin (w m) x) with h | h <;> rw [h]
      · linarith [le_max_right (-lin (w m) x - j) 0]
      · linarith [le_max_right (lin (w m) x - j) 0]
    have h3 := mul_le_mul_of_nonneg_left h2 kp.le
    linarith [(abs_le.1 a1).1, (abs_le.1 a2).1]
  refine le_trans ?_ h1
  rw [sum_sub_distrib, ← mul_sum, ← Ex_sum, sum_const, nsmul_eq_mul]
  have hcard : (#(Tl L.p l) : ℝ) * (4 * e) ≤ ε / 2 := by
    have h2 : (#(Tl L.p l) : ℝ) ≤ l := by
      have := (card_filter_le (Icc 1 l) fun j => j % 2 = (L.p : ℕ)).trans (by simp : #(Icc 1 l) ≤ l)
      exact_mod_cast this
    calc _ ≤ (l : ℝ) * (4 * e) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by rw [he]; field_simp; norm_num
  have hH : Ex (fun x => H L.p (lin (w m) x)) ≤ (if L.p = 0 then Ex (fun x => |lin (w m) x|) else 0)
      + Ex (fun x => ∑ j ∈ Tl L.p l, 2 * max (|lin (w m) x| - j) 0) + 3 * S ^ 2 / l := by
    have h2 : ∀ x, H L.p (lin (w m) x) ≤ (if L.p = 0 then |lin (w m) x| else 0) + ∑ j ∈ Tl L.p l, 2 * max (|lin (w m) x| - j) 0
        + 1 / l * lin (w m) x ^ 4 := fun x => by
      refine (H_trunc L.p _ l).trans (add_le_add le_rfl ?_)
      split_ifs with h
      · have h3 : (l : ℝ) * 1 ≤ lin (w m) x ^ 2 := by
          rw [← sq_abs]; nlinarith
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (lin (w m) x)]
      · positivity
    refine (Ex_mono h2).trans ?_
    rw [Ex_add, Ex_add, Ex_mul_left, Ex_four]
    have h3 : Ex (fun x => if L.p = 0 then |lin (w m) x| else 0) = if L.p = 0 then Ex (fun x => |lin (w m) x|) else 0 := by
      split_ifs <;> simp
    rw [h3]
    have h4 : 0 ≤ ∑ i, w m i ^ 4 := sum_nonneg fun i _ => by positivity
    have h5 : dot (w m) (w m) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (dot_self_nonneg _) (hS m) 2
    have h6 : 1 / (l : ℝ) * (3 * dot (w m) (w m) ^ 2 - 2 * ∑ i, w m i ^ 4) ≤ 1 / l * (3 * S ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h7 : 1 / (l : ℝ) * (3 * S ^ 2) = 3 * S ^ 2 / l := by ring
    linarith
  have h8 : k0 * (3 * S ^ 2 / l) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
  have h9 := mul_le_mul_of_nonneg_left hH kp.le
  linarith

/-! ## The two bounds -/

theorem Lat.sqrt_top (L : Lat n) : Tendsto (fun m => √(L.N m)) atTop atTop := tendsto_sqrt_atTop.comp L.N_top

theorem Lat.Orth.tendsto {L : Lat n} {w : ∀ m, Fin (n m) → ℝ} (ho : L.Orth w) {S : ℝ} (hS : ∀ m, dot (w m) (w m) ≤ S) :
    Tendsto (fun m => dot (w m) (L.kr m) / √(L.N m)) atTop (𝓝 0) := by
  have S0 : 0 ≤ S := (dot_self_nonneg (w 0)).trans (hS 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [ho (ε / (2 * (√S + 1))) (by positivity), L.sqrt_top.eventually_ge_atTop 1] with m h1 h2
  have N0 : 0 < √(L.N m) := by linarith
  rw [dist_zero_right, norm_eq_abs, abs_div, abs_of_pos N0, div_lt_iff₀ N0]
  refine h1.trans_lt ?_
  have h3 : √(dot (w m) (w m)) ≤ √S := sqrt_le_sqrt (hS m)
  calc _ ≤ ε / (2 * (√S + 1)) * √(L.N m) * (√S + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ε / 2 * √(L.N m) := by field_simp
    _ < _ := by nlinarith

/-- The vectors orthogonal to `k + w` are almost orthogonal to `k`. -/
theorem Lat.orth_of (L : Lat n) (w : ∀ m, Fin (n m) → ℝ) (S : ℝ) (hS : ∀ m, dot (w m) (w m) ≤ S)
    (hw : ∀ m, dot (w m) (L.kr m + w m) = 0) : L.Orth w := by
  intro ε hε
  filter_upwards [L.sqrt_top.eventually_ge_atTop (√S / ε)] with m h1
  have h2 := hw m
  rw [dot_add_right] at h2
  rw [show dot (w m) (L.kr m) = -dot (w m) (w m) by linarith, abs_neg, abs_of_nonneg (dot_self_nonneg _)]
  rw [div_le_iff₀ hε] at h1
  have h3 : √(dot (w m) (w m)) ≤ √S := sqrt_le_sqrt (hS m)
  calc dot (w m) (w m) = √(dot (w m) (w m)) * √(dot (w m) (w m)) := (mul_self_sqrt (dot_self_nonneg _)).symm
    _ ≤ (ε * √(L.N m)) * √(dot (w m) (w m)) := mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _)

/-- `sign_lin` for bounded vectors. -/
theorem Lat.sign_bdd (L : Lat n) (w : ∀ m, Fin (n m) → ℝ) (S : ℝ) (hS : ∀ m, dot (w m) (w m) ≤ S)
    (ho : Tendsto (fun m => dot (w m) (L.kr m) / √(L.N m)) atTop (𝓝 0)) : ∀ ε > 0, ∀ᶠ m in atTop,
    |√(L.N m) * Ex (fun x => Real.sign (lin (L.kr m) x) * lin (w m) x) - k0 * dot (w m) (L.kr m)| ≤ ε := by
  intro ε hε
  have S0 : 0 ≤ S := (dot_self_nonneg (w 0)).trans (hS 0)
  set s := S + 1 with hs
  have s0 : 0 < s := by linarith
  have hv : ∀ m, dot (s⁻¹ • w m) (s⁻¹ • w m) ≤ 1 := fun m => by
    rw [dot_smul_left, dot_smul_right, ← mul_assoc, ← sq, inv_pow, ← div_eq_inv_mul, div_le_one (by positivity)]
    exact (hS m).trans (by nlinarith)
  have ho' : Tendsto (fun m => dot (s⁻¹ • w m) (L.kr m) / √(L.N m)) atTop (𝓝 0) := by
    have := ho.const_mul s⁻¹
    rw [mul_zero] at this
    refine this.congr fun m => ?_
    rw [dot_smul_left]; ring
  filter_upwards [L.sign_lin (fun m => s⁻¹ • w m) hv ho' (ε / s) (by positivity)] with m h
  have e : ∀ x, Real.sign (lin (L.kr m) x) * lin (s⁻¹ • w m) x = s⁻¹ * (Real.sign (lin (L.kr m) x) * lin (w m) x) := fun x => by rw [lin_smul]; ring
  rw [Ex_congr e, Ex_mul_left, dot_smul_left] at h
  have e2 : √(L.N m) * (s⁻¹ * Ex (fun x => Real.sign (lin (L.kr m) x) * lin (w m) x)) - k0 * (s⁻¹ * dot (w m) (L.kr m))
      = s⁻¹ * (√(L.N m) * Ex (fun x => Real.sign (lin (L.kr m) x) * lin (w m) x) - k0 * dot (w m) (L.kr m)) := by ring
  rw [e2, abs_mul, abs_of_pos (by positivity), ← div_eq_inv_mul, div_le_div_iff_of_pos_right s0] at h
  exact h

/-- The first moment of `k + w`. -/
theorem Lat.moment_lower (L : Lat n) (w : ∀ m, Fin (n m) → ℝ) (S : ℝ) (hS : ∀ m, dot (w m) (w m) ≤ S)
    (ho : Tendsto (fun m => dot (w m) (L.kr m) / √(L.N m)) atTop (𝓝 0)) : ∀ ε > 0, ∀ᶠ m in atTop,
    k0 * (L.N m + L.b4 m / 12 - (if L.p = 0 then 1 / 3 else -(1 / 6)) + dot (w m) (L.kr m) + Ex (fun x => H L.p (lin (w m) x)) - ε)
      ≤ √(L.N m) * Ex fun x => |lin (L.kr m + w m) x| := by
  intro ε hε
  have kp := k0_pos
  obtain ⟨l, hl⟩ := L.rest_lower w S hS ho (k0 * ε / 4) (by positivity)
  have h0 : L.p = 0 → ∀ᶠ m in atTop, |√(L.N m) * Ex (fun x => max (lin (w m) x - 0) 0 * (if lin (L.kr m) x = ((0 : ℤ) : ℝ) then 1 else 0))
      - k0 * Ex (fun x => max (lin (w m) x - 0) 0)| ≤ k0 * ε / 16 := fun hp => L.slice_max w S hS ho 0 (by simp [hp]) 0 _ (by positivity)
  have hn : L.p = 0 → ∀ᶠ m in atTop, k0 * Ex (fun x => |lin (w m) x|) - k0 * ε / 4
      ≤ √(L.N m) * Ex (fun x => |lin (w m) x| * (if lin (L.kr m) x = 0 then 1 else 0)) := fun hp => by
    have hneg : Tendsto (fun m => dot (-w m) (L.kr m) / √(L.N m)) atTop (𝓝 0) := by
      have := ho.neg
      rw [neg_zero] at this
      refine this.congr fun m => ?_
      rw [← neg_one_smul ℝ (w m), dot_smul_left]; ring
    have hSn : ∀ m, dot (-w m) (-w m) ≤ S := fun m => by
      rw [← neg_one_smul ℝ (w m), dot_smul_left, dot_smul_right]; linarith [hS m]
    have ln : ∀ m x, lin (-w m) x = -lin (w m) x := fun m x => by rw [← neg_one_smul ℝ (w m), lin_smul]; ring
    filter_upwards [h0 hp, L.slice_max (fun m => -w m) S hSn hneg 0 (by simp [hp]) 0 (k0 * ε / 16) (by positivity)] with m h1 h2
    simp only [ln, sub_zero, Int.cast_zero] at h1 h2
    have e : ∀ y : ℝ, |y| = max y 0 + max (-y) 0 := fun y => by
      rcases le_total 0 y with h | h
      · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith), add_zero]
      · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith), zero_add]
    simp only [e (lin (w m) _), add_mul, Ex_add]
    have : 0 < k0 * ε := by positivity
    linarith [(abs_le.1 h1).1, (abs_le.1 h2).1]
  have hn' : ∀ᶠ m in atTop, k0 * (if L.p = 0 then Ex (fun x => |lin (w m) x|) else 0) - k0 * ε / 4
      ≤ √(L.N m) * Ex (fun x => |lin (w m) x| * (if lin (L.kr m) x = 0 then 1 else 0)) := by
    by_cases hp : L.p = 0
    · simp only [hp, ite_true]; exact hn hp
    · refine Eventually.of_forall fun m => ?_
      simp only [hp, ite_false, mul_zero, zero_sub]
      have h1 : 0 ≤ √(L.N m) * Ex (fun x => |lin (w m) x| * (if lin (L.kr m) x = 0 then 1 else 0)) :=
        mul_nonneg (sqrt_nonneg _) (Ex_nonneg fun x => mul_nonneg (abs_nonneg _) (by split_ifs <;> norm_num))
      have : 0 < k0 * ε := by positivity
      linarith
  filter_upwards [hl, hn', L.sign_bdd w S hS ho (k0 * ε / 4) (by positivity), L.first_moment (ε / 4) (by positivity), L.N_top.eventually_ge_atTop 1] with m a1 a2 a3 a4 a5
  have N0 : 0 < √(L.N m) := sqrt_pos.2 (by linarith)
  have h1 := Ex_mono fun x => abs_add_ge (Tl L.p l) (fun j hj => one_le_Tl hj) (lin (L.kr m) x) (lin (w m) x)
  rw [Ex_add, Ex_add, Ex_add] at h1
  simp only [← lin_add] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 N0.le
  rw [div_mul_eq_mul_div, div_le_iff₀ N0] at a4
  have h3 := (abs_le.1 a3).1
  refine le_trans ?_ h2
  linarith

theorem sd_sq_H (p : Fin 2) (y : ℝ) : 2 * H p y = y ^ 2 + (if p = 0 then 1 else 0) - sd p y ^ 2 := by
  fin_cases p <;> simp [H] <;> ring

theorem Lat.excess_a (L : Lat n) (w : ∀ m, Fin (n m) → ℝ) (S : ℝ) (hS : ∀ m, dot (w m) (w m) ≤ S) (ho : L.Orth w) :
    ∀ ε > 0, ∀ᶠ m in atTop, k0 ^ 2 * (1 + (L.b4 m / 6 + 1 / 3 - Ex (fun x => sd L.p (lin (w m) x) ^ 2) - ε) / L.N m)
      ≤ (Ex fun x => |lin (L.kr m + w m) x|) ^ 2 / dot (L.kr m + w m) (L.kr m + w m) := by
  intro ε hε
  have ho' := ho.tendsto hS
  have S0 : 0 ≤ S := (dot_self_nonneg (w 0)).trans (hS 0)
  have B0 : 0 ≤ L.B := by
    obtain ⟨m, h1, h2⟩ := (L.one_le_b4.and L.b4_le).exists; linarith
  set A := L.B + 2 + ε with hA
  have A0 : 0 < A := by positivity
  set δ := min (1 / 8) (ε / (8 * A)) with hδ
  have δ0 : 0 < δ := by positivity
  have δ1 : δ ≤ 1 / 8 := min_le_left _ _
  have δ2 : 8 * A * δ ≤ ε := by have := min_le_right (1 / 8) (ε / (8 * A)); rw [← hδ, le_div_iff₀ (by positivity)] at this; linarith
  have hsmall : ∀ᶠ m in atTop, |dot (w m) (L.kr m)| ≤ δ * √(L.N m) := by
    filter_upwards [(Metric.tendsto_nhds.1 ho') δ δ0, L.sqrt_top.eventually_ge_atTop 1] with m h1 h2
    have N0 : 0 < √(L.N m) := by linarith
    rw [dist_zero_right, norm_eq_abs, abs_div, abs_of_pos N0, div_lt_iff₀ N0] at h1
    exact h1.le
  filter_upwards [L.moment_lower w S hS ho' (ε / 4) (by positivity), hsmall, L.one_le_b4, L.b4_le, L.N_top.eventually_ge_atTop (4 * S * A / ε + 4 * A + 4)] with m h1 h2 h3 h4 h5
  have hS' := hS m
  have σ0 := dot_self_nonneg (w m)
  have N1 : 1 ≤ L.N m := by linarith [(by positivity : 0 ≤ 4 * S * A / ε)]
  have N2 : 4 * S * A ≤ ε * L.N m := by
    have : 4 * S * A / ε ≤ L.N m := by linarith
    rw [div_le_iff₀ hε] at this; linarith
  have r1 : √(L.N m) ≤ L.N m := by
    rw [sqrt_le_left (by linarith)]; nlinarith
  have rs : √(L.N m) ^ 2 = L.N m := sq_sqrt (by linarith)
  have N0 : 0 < √(L.N m) := sqrt_pos.2 (by linarith)
  have hH : 2 * Ex (fun x => H L.p (lin (w m) x)) = dot (w m) (w m) + (if L.p = 0 then 1 else 0) - Ex (fun x => sd L.p (lin (w m) x) ^ 2) := by
    rw [← Ex_mul_left, Ex_congr fun x => sd_sq_H L.p _, Ex_sub, Ex_add, Ex_sq, Ex_const]
  have s0 : 0 ≤ Ex (fun x => sd L.p (lin (w m) x) ^ 2) := Ex_nonneg fun x => sq_nonneg _
  have s1 : Ex (fun x => sd L.p (lin (w m) x) ^ 2) ≤ 1 := by
    refine (Ex_mono fun x => ?_).trans (le_of_eq (Ex_const 1))
    exact pow_le_one₀ (sd_nonneg _ _) (sd_le_one _ _)
  rw [dot_add_self, ← L.N_eq, dot_comm (L.kr m)]
  set N := L.N m
  set κ := dot (w m) (L.kr m)
  set σ := dot (w m) (w m)
  set E := Ex fun x => |lin (L.kr m + w m) x|
  set s := Ex (fun x => sd L.p (lin (w m) x) ^ 2)
  set h := Ex (fun x => H L.p (lin (w m) x))
  set b := L.b4 m
  obtain ⟨k1, k2⟩ := abs_le.1 h2
  have k3 : |κ| ≤ δ * N := h2.trans (mul_le_mul_of_nonneg_left r1 δ0.le)
  obtain ⟨k4, k5⟩ := abs_le.1 k3
  have Z0 : 0 < N + 2 * κ + σ := by nlinarith
  -- `X = N + κ + Y` and `2 Y = b / 6 + 1 / 3 + σ - s - ε / 2`
  set Y := (b / 6 + 1 / 3 + σ - s - ε / 2) / 2 with hY
  have hX : N + b / 12 - (if L.p = 0 then 1 / 3 else -(1 / 6)) + κ + h - ε / 4 = N + κ + Y := by
    rw [hY]; split_ifs at hH ⊢ <;> linarith
  rw [hX] at h1
  have Y0 : -A ≤ Y := by rw [hY, hA]; linarith
  have X0 : 0 ≤ N + κ + Y := by
    have : 0 ≤ 4 * S * A / ε := by positivity
    nlinarith
  have h6 := pow_le_pow_left₀ (mul_nonneg k0_pos.le X0) h1 2
  rw [mul_pow, mul_pow, rs] at h6
  rw [le_div_iff₀ Z0]
  have key : (N + (b / 6 + 1 / 3 - s - ε)) * (N + 2 * κ + σ) ≤ (N + κ + Y) ^ 2 := by
    have e : (N + κ + Y) ^ 2 - (N + (b / 6 + 1 / 3 - s - ε)) * (N + 2 * κ + σ)
        = (κ + Y) ^ 2 + ε / 2 * N - (2 * κ + σ) * (b / 6 + 1 / 3 - s - ε) := by rw [hY]; ring
    have h7 : (2 * κ + σ) * (b / 6 + 1 / 3 - s - ε) ≤ (2 * (δ * N) + S) * A := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
      · exact abs_le.2 ⟨by linarith, by linarith⟩
      · exact abs_le.2 ⟨by rw [hA]; linarith, by rw [hA]; linarith⟩
    have h8 : 2 * (δ * N) * A ≤ ε / 4 * N := by nlinarith
    nlinarith [sq_nonneg (κ + Y)]
  have h9 : k0 ^ 2 * ((N + (b / 6 + 1 / 3 - s - ε)) * (N + 2 * κ + σ)) ≤ N * E ^ 2 := (mul_le_mul_of_nonneg_left key (sq_nonneg _)).trans h6
  have hN : 0 < N := by linarith
  have e2 : k0 ^ 2 * (1 + (b / 6 + 1 / 3 - s - ε) / N) * (N + 2 * κ + σ) = k0 ^ 2 * ((N + (b / 6 + 1 / 3 - s - ε)) * (N + 2 * κ + σ)) / N := by
    field_simp
  rw [e2, div_le_iff₀ hN]; linarith

theorem Lat.excess_b (L : Lat n) (hp : L.p = 0) (w : ∀ m, Fin (n m) → ℝ) (S : ℝ) (hS : ∀ m, dot (w m) (w m) ≤ S)
    (hw : ∀ m, dot (w m) (L.kr m + w m) = 0) : ∀ ε > 0, ∀ᶠ m in atTop,
    ∀ f : Cube (n m) → ℝ, (∀ x, |f x| ≤ 1) → (∀ x, f x * lin (L.kr m + w m) x = |lin (L.kr m + w m) x|) →
      k0 * (Ex (fun x => H 0 (lin (w m) x)) - dot (w m) (w m) - ε * √(dot (w m) (w m)))
        ≤ √(L.N m) * Ex fun x => f x * lin (w m) x := by
  intro ε hε
  have kp := k0_pos
  have hκ : ∀ m, dot (w m) (L.kr m) = -dot (w m) (w m) := fun m => by have := hw m; rw [dot_add_right] at this; linarith
  set σ : ℕ → ℝ := fun m => √(dot (w m) (w m)) with hσ
  have σ0 : ∀ m, 0 ≤ σ m := fun m => sqrt_nonneg _
  have σ2 : ∀ m, σ m ^ 2 = dot (w m) (w m) := fun m => sq_sqrt (dot_self_nonneg _)
  set v : ∀ m, Fin (n m) → ℝ := fun m => (σ m)⁻¹ • w m with hv
  have ev : ∀ m, w m = σ m • v m := fun m => by
    rcases (σ0 m).eq_or_lt with h | h
    · have h1 : w m = 0 := (dot_self_eq_zero _).1 (by rw [← σ2, ← h]; norm_num)
      simp [hv, h1]
    · rw [hv, smul_smul, mul_inv_cancel₀ h.ne', one_smul]
  have hv1 : ∀ m, dot (v m) (v m) ≤ 1 := fun m => by
    rw [hv, dot_smul_left, dot_smul_right, ← σ2]
    rcases (σ0 m).eq_or_lt with h | h
    · simp [← h]
    · rw [← mul_assoc, ← mul_inv, ← sq, inv_mul_cancel₀ (by positivity)]
  have hvk : ∀ m, dot (v m) (L.kr m) = -σ m := fun m => by
    rw [hv, dot_smul_left, hκ, ← σ2]
    rcases (σ0 m).eq_or_lt with h | h
    · simp [← h]
    · field_simp
  have hv0 : Tendsto (fun m => dot (v m) (L.kr m) / √(L.N m)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun m => √S / √(L.N m)) (fun m => ?_) (L.sqrt_top.const_div_atTop _)
    rw [hvk, norm_div, norm_neg, norm_eq_abs, norm_eq_abs, abs_of_nonneg (σ0 m), abs_of_nonneg (sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right (sqrt_le_sqrt (hS m)) (sqrt_nonneg _)
  have ho' := (L.orth_of w S hS hw).tendsto hS
  obtain ⟨l, hl⟩ := L.rest_lower w S hS ho' (k0 * ε ^ 2 / 4) (by positivity)
  have h2 := L.slice v hv1 hv0 (fun _ => 0) (fun _ => by simp [hp]) (by simp) (fun _ => 0) 0 (fun _ => by simp) (fun y => |y|) (Or.inl rfl) (k0 * ε / 4) (by positivity)
  filter_upwards [hl, h2, L.sign_lin v hv1 hv0 (k0 * ε / 4) (by positivity)] with m a1 a2 a3 f hf hf'
  simp only [hp, ite_true] at a1
  simp only [add_zero, Int.cast_zero] at a2
  have N0 : 0 ≤ √(L.N m) := sqrt_nonneg _
  have s0 := σ0 m
  have hpt : ∀ x, Real.sign (lin (L.kr m) x) * lin (w m) x + |lin (w m) x| * (if lin (L.kr m) x = 0 then 1 else 0)
      + rest (Tl 0 l) (lin (L.kr m) x) (lin (w m) x) ≤ f x * lin (w m) x := fun x => by
    have h1 := abs_add_ge (Tl 0 l) (fun j hj => one_le_Tl hj) (lin (L.kr m) x) (lin (w m) x)
    have h2 := hf' x
    rw [lin_add] at h2
    have h3 : f x * lin (L.kr m) x ≤ |lin (L.kr m) x| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hf x)
    linarith
  have h1 := mul_le_mul_of_nonneg_left (Ex_mono hpt) N0
  rw [Ex_add, Ex_add] at h1
  refine le_trans ?_ h1
  have e1 : Ex (fun x => Real.sign (lin (L.kr m) x) * lin (w m) x) = σ m * Ex (fun x => Real.sign (lin (L.kr m) x) * lin (v m) x) := by
    rw [← Ex_mul_left]; refine Ex_congr fun x => ?_
    conv_lhs => rw [ev m, lin_smul]
    ring
  have e2 : Ex (fun x => |lin (w m) x| * (if lin (L.kr m) x = 0 then 1 else 0)) = σ m * Ex (fun x => |lin (v m) x| * (if lin (L.kr m) x = 0 then 1 else 0)) := by
    rw [← Ex_mul_left]; refine Ex_congr fun x => ?_
    conv_lhs => rw [ev m, lin_smul, abs_mul, abs_of_nonneg s0]
    ring
  have e3 : Ex (fun x => |lin (w m) x|) = σ m * Ex (fun x => |lin (v m) x|) := by
    rw [← Ex_mul_left]; refine Ex_congr fun x => ?_
    conv_lhs => rw [ev m, lin_smul, abs_mul, abs_of_nonneg s0]
  have b1 := mul_le_mul_of_nonneg_left (abs_le.1 a3).1 s0
  have b2 := mul_le_mul_of_nonneg_left (abs_le.1 a2).1 s0
  rw [hvk] at b1
  have hr0 : 0 ≤ √(L.N m) * Ex fun x => rest (Tl 0 l) (lin (L.kr m) x) (lin (w m) x) := mul_nonneg N0 (Ex_nonneg fun x => rest_nonneg _ _ _)
  have hH : Ex (fun x => H 0 (lin (w m) x)) ≤ Ex (fun x => |lin (w m) x|) + σ m ^ 2 := by
    refine (Ex_mono fun x => H_le _).trans (le_of_eq ?_)
    rw [Ex_add, Ex_sq, σ2]
  have hrest : k0 * (Ex (fun x => H 0 (lin (w m) x)) - Ex (fun x => |lin (w m) x|)) - k0 * ε * σ m / 2
      ≤ √(L.N m) * Ex fun x => rest (Tl 0 l) (lin (L.kr m) x) (lin (w m) x) := by
    by_cases hc : ε / 2 ≤ σ m
    · refine le_trans ?_ a1
      have : k0 * ε * (ε / 2) ≤ k0 * ε * σ m := mul_le_mul_of_nonneg_left hc (by positivity)
      linarith
    · push Not at hc
      refine le_trans ?_ hr0
      have h3 : σ m ^ 2 ≤ ε / 2 * σ m := by nlinarith
      have h4 := mul_le_mul_of_nonneg_left (hH.trans (add_le_add le_rfl h3)) kp.le
      linarith
  rw [e1, e2]
  rw [e3] at hrest
  change k0 * (_ - _ - ε * σ m) ≤ _
  rw [← σ2]
  linarith

theorem Lat.excess (L : Lat n) (w : ∀ m, Fin (n m) → ℝ) (S : ℝ) (hS : ∀ m, dot (w m) (w m) ≤ S)
    (hw : ∀ m, dot (w m) (L.kr m + w m) = 0) : ∀ ε > 0, ∀ᶠ m in atTop,
    k0 ^ 2 * (1 + ((L.b4 m - 1) / 6 + Delta L.p (w m) - ε) / L.N m) ≤ W (L.kr m + w m) := by
  intro ε hε
  have ho := L.orth_of w S hS hw
  have sgn : ∀ y : ℝ, Real.sign y * y = |y| := fun y => by
    rcases lt_trichotomy y 0 with h | h | h
    · rw [Real.sign_of_neg h, abs_of_neg h]; ring
    · simp [h]
    · rw [Real.sign_of_pos h, abs_of_pos h]; ring
  have sgn1 : ∀ y : ℝ, |Real.sign y| ≤ 1 := fun y => by
    rcases Real.sign_apply_eq y with h | h | h <;> rw [h] <;> simp
  have hW : ∀ m, (Ex fun x => |lin (L.kr m + w m) x|) ^ 2 / dot (L.kr m + w m) (L.kr m + w m)
      + (Ex fun x => Real.sign (lin (L.kr m + w m) x) * lin (w m) x) ^ 2 / dot (w m) (w m) ≤ W (L.kr m + w m) := fun m => by
    have h := W_ge (L.kr m + w m) (r := 2) ![L.kr m + w m, w m] fun p q hpq => by
      fin_cases p <;> fin_cases q
      · exact absurd rfl hpq
      · simpa [dot_comm] using hw m
      · simpa using hw m
      · exact absurd rfl hpq
    rw [Fin.sum_univ_two] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sgn] at h
    exact h
  by_cases hp : L.p = 0
  · filter_upwards [L.excess_a w S hS ho (ε / 2) (by positivity), L.excess_b hp w S hS hw (min 1 (ε / 4)) (by positivity), L.N_top.eventually_ge_atTop 1] with m a1 a2 a3
    refine le_trans ?_ (hW m)
    have hN : 0 < L.N m := by linarith
    have b := a2 (fun x => Real.sign (lin (L.kr m + w m) x)) (fun x => sgn1 _) fun x => sgn _
    set e := min 1 (ε / 4) with he
    have e0 : 0 < e := by positivity
    have e1 : e ≤ 1 := min_le_left _ _
    have e2 : e ≤ ε / 4 := min_le_right _ _
    simp only [hp, Delta, ite_true] at a1 ⊢
    set P := Ex (fun x => H 0 (lin (w m) x)) - dot (w m) (w m) with hP
    set F := Ex fun x => Real.sign (lin (L.kr m + w m) x) * lin (w m) x
    set σ := √(dot (w m) (w m)) with hσ
    have σ0 : 0 ≤ σ := sqrt_nonneg _
    have σ2 : dot (w m) (w m) = σ ^ 2 := (sq_sqrt (dot_self_nonneg _)).symm
    have hPσ : P ≤ σ := by
      have h1 : Ex (fun x => H 0 (lin (w m) x)) ≤ Ex (fun x => |lin (w m) x|) + dot (w m) (w m) := by
        refine (Ex_mono fun x => H_le _).trans (le_of_eq ?_)
        rw [Ex_add, Ex_sq]
      linarith [Ex_abs_le (w m)]
    have second : k0 ^ 2 * (((max P 0) ^ 2 / dot (w m) (w m) - 2 * e) / L.N m) ≤ F ^ 2 / dot (w m) (w m) := by
      rw [σ2]
      rcases σ0.eq_or_lt with h | h
      · rw [← h]
        have h1 : 0 ≤ k0 ^ 2 * (2 * e / L.N m) := by positivity
        have h2 : k0 ^ 2 * ((max P 0 ^ 2 / 0 ^ 2 - 2 * e) / L.N m) = -(k0 ^ 2 * (2 * e / L.N m)) := by norm_num; ring
        rw [h2]; norm_num; positivity
      · rw [mul_div_assoc', div_le_iff₀ hN, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have rs : √(L.N m) ^ 2 = L.N m := sq_sqrt hN.le
        by_cases hc : 0 ≤ P - e * σ
        · have hP0 : 0 ≤ P := by nlinarith
          have h1 := pow_le_pow_left₀ (mul_nonneg k0_pos.le hc) b 2
          rw [mul_pow, mul_pow, rs] at h1
          rw [max_eq_left hP0]
          have h2 : (P ^ 2 / σ ^ 2 - 2 * e) * σ ^ 2 = P ^ 2 - 2 * e * σ ^ 2 := by field_simp
          have h3 : P ^ 2 - 2 * e * σ ^ 2 ≤ (P - e * σ) ^ 2 := by nlinarith [mul_nonneg (mul_nonneg e0.le σ0) (sub_nonneg.2 hPσ), sq_nonneg (e * σ)]
          rw [mul_assoc, h2]
          have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg k0)
          linarith
        · push Not at hc
          have h1 : max P 0 ≤ e * σ := max_le (by linarith) (by positivity)
          have h2 : (max P 0) ^ 2 ≤ (e * σ) ^ 2 := pow_le_pow_left₀ (le_max_right _ _) h1 2
          have h3 : (max P 0 ^ 2 / σ ^ 2 - 2 * e) * σ ^ 2 = max P 0 ^ 2 - 2 * e * σ ^ 2 := by field_simp
          have h4 : max P 0 ^ 2 - 2 * e * σ ^ 2 ≤ 0 := by nlinarith [mul_nonneg e0.le (sq_nonneg σ)]
          rw [mul_assoc, h3]
          have h5 : k0 ^ 2 * (max P 0 ^ 2 - 2 * e * σ ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h4
          have h6 : 0 ≤ F ^ 2 * L.N m := by positivity
          linarith
    refine le_trans ?_ (add_le_add a1 second)
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [add_assoc, ← add_div]
    refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hN.le)
    linarith
  · have hp1 : L.p = 1 := by omega
    filter_upwards [L.excess_a w S hS ho ε hε, L.N_top.eventually_ge_atTop 1] with m a1 a3
    refine le_trans ?_ (hW m)
    have h1 : 0 ≤ (Ex fun x => Real.sign (lin (L.kr m + w m) x) * lin (w m) x) ^ 2 / dot (w m) (w m) := div_nonneg (sq_nonneg _) (dot_self_nonneg _)
    refine le_trans ?_ (a1.trans (le_add_of_nonneg_right h1))
    refine le_of_eq ?_
    simp only [hp1, Delta, one_ne_zero, ite_false]
    congr 3; ring

end Halfspace
