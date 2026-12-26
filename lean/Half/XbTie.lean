import Half.XbMasks

/-! # Uniform estimates on the ties of a half-integer perturbation -/

namespace Halfspace.X
open Real Finset
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {p : Fin 2} {d : ℝ} {A : Finset (Fin n)} {U v : Fin n → ℝ}

def tieMask (p : Fin 2) (U : Fin n → ℝ) (x : Cube n) : ℝ :=
  ∑ j ∈ grid p, hit j (lin U x)

lemma tie_indicator (hu : IsHalf A U) (ha : Even A.card) (h₄ : A.card ≤ 44) (p : Fin 2) :
    ∃ ν : ℝ, (ν = 1 ∨ ν = -1) ∧ ∀ x : Cube n, tieMask p U x = if ∏ i ∈ A, sg (x i) = ν then 1 else 0 := by
  obtain ⟨ν,hν,h⟩ := half_vals hu ha p
  refine ⟨ν,hν,fun x => ?_⟩
  obtain ⟨l,hl,-,he⟩ := h x
  have hh := half_range hu h₄ x
  rw [hl] at hh
  rw [tieMask, hl, hit_sum p (by exact_mod_cast hh : |l| ≤ 22)]
  simp only [he]

lemma tie_mask (hu : IsHalf A U) (ha : Even A.card) (h₄ : A.card ≤ 44) (p : Fin 2) :
    Mask A (tieMask p U) := by
  obtain ⟨ν,-,h⟩ := tie_indicator hu ha h₄ p
  refine ⟨fun x y he => by simp only [tieMask, lin_dep hu.2 he], fun x => ?_⟩
  rw [h]; split <;> norm_num

lemma tie_grid {ψ : ℝ → ℝ} {u l : ℝ} (h : Narrow k p d) (hu : IsHalf A U)
    (h₄ : A.card ≤ 44) (hv : dot v v ≤ 1) (ht : Test ψ u l 0) (hc : (8*u+34*l)*1.025*1.02 ≤ 40) :
    |Ex (fun x => ψ (lin v x) * (if lin (kr k + U) x = 0 then 1 else 0)) / P k -
      E k p.val (fun x => tieMask p U x * ψ (lin v x))| ≤ 132*(40*z k) := by
  let B := fun (j : ℤ) (x : Cube n) => hit j (lin U x) * ψ (lin v x)
  have hs (j : ℤ) (_ : j ∈ grid p) : Step k (B j) 40 := by
    have hd : Mask A (fun x => hit j (lin U x)) := by
      refine ⟨fun x y he => by rw [lin_dep hu.2 he], fun x => ?_⟩
      unfold hit; split <;> norm_num
    exact simple_step h hv hd h₄ ht hc
  have he (x : Cube n) (j : ℤ) (hj : lin (kr k) x = j) :
      ψ (lin v x) * (if lin (kr k + U) x = 0 then 1 else 0) = B j x := by
    rw [lin_add, hj, mul_comm]; rfl
  have hz (x : Cube n) (j : ℤ) (hj : 22 < |(j:ℝ)|) : B j x = 0 := by
    have hn : (j:ℝ) + lin U x ≠ 0 := by
      intro he
      rw [eq_neg_of_add_eq_zero_left he, abs_neg] at hj
      linarith [half_range hu h₄ x]
    simp [B, hit, hn]
  have hh := grid_move h.toProfile B (by norm_num) hs
  rw [expand_grid h.toProfile B _ he hz]
  simpa only [B, ← sum_mul, tieMask] using hh

lemma tie_exists (h : Narrow k p d) (hu : IsHalf A U) (ha : Even A.card) (h₂ : 2 ≤ A.card) (h₄ : A.card ≤ 44) :
    ∃ x, lin (kr k + U) x = 0 := by
  have hi := tie_grid (v := 0) h hu h₄ (by simp) test_one (by norm_num)
  have ht := transfer_one h (tie_mask hu ha h₄ p) h₄
  obtain ⟨ν,hν,hh⟩ := tie_indicator hu ha h₄ p
  have hm : Ex (tieMask p U) = 1/2 := (Ex_congr hh).trans (prod_sg_half (card_pos.mp (by omega)) hν)
  by_contra! hn
  simp only [hn, ite_false, mul_zero, Ex_const, zero_div, mul_one] at hi
  linarith [(abs_le.mp ht).1, (abs_le.mp hi).1, h.tiny]

lemma tie_lower (hu : IsHalf A U) (ha : Even A.card) (h₂ : 2 ≤ A.card) (h₄ : A.card ≤ 44)
    (hp : A.card = 2 → p = 0) (hv : dot v v = 1) (ho : A.card = 2 → dot v U = 0) :
    1/5 ≤ Ex (fun x => tieMask p U x * |lin v x|) := by
  by_cases h : A.card = 2
  · obtain ⟨u,hu',he⟩ := hu.pair h
    have ho' := ho h
    rw [he,dot_smul_right] at ho'
    have h₁ := pair_lower u hu' v hv (by linarith)
    refine le_trans (le_trans ?_ h₁) (Ex_mono fun x => ?_)
    · rw [le_div_iff₀ (by positivity)]; nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    rw [mul_comm, hp h, tieMask, he, lin_smul]
    split_ifs with hx
    · have hh := hit_sum 0 (l := 0) (by norm_num)
      norm_num at hh
      rw [hx, mul_zero, hh]
    · rw [zero_mul]
      exact mul_nonneg (sum_nonneg fun _ _ => by unfold hit; split <;> norm_num) (abs_nonneg _)
  · have h' : 4 ≤ A.card := by obtain ⟨r,hr⟩ := ha; omega
    obtain ⟨ν,hν,hh⟩ := tie_indicator hu ha h₄ p
    exact (cond_lower A h' ν hν v hv).trans (le_of_eq (Ex_congr fun x => by rw [hh,mul_comm]))

theorem tie_estimates (h : Narrow k p d) (he : Estimates k p d) (hu : IsHalf A U)
    (ha : Even A.card) (h₂ : 2 ≤ A.card) (h₄ : A.card ≤ 44) (hp : A.card = 2 → p = 0) :
    (N k + dot (kr k) U + dot U U / 2 - 0.011 ≤ Ex (fun x => |lin (kr k + U) x|) / P k) ∧
    (∃ x, lin (kr k + U) x = 0) ∧
    ∀ v : Fin n → ℝ, dot v v = 1 → dot v (kr k + U) = 0 → (A.card = 2 → dot v U = 0) →
      |Ex (fun x => Real.sign (lin (kr k + U) x) * lin v x) / P k| ≤ 0.002 ∧
      0.19 ≤ Ex (fun x => |lin v x| * (if lin (kr k + U) x = 0 then 1 else 0)) / P k := by
  refine ⟨half_first h he hu ha h₂ h₄, tie_exists h hu ha h₂ h₄, fun v hv ho hv' =>
    ⟨half_corr h he hu ha h₄ hv ho, ?_⟩⟩
  have h₁ := tie_grid h hu h₄ hv.le test_abs (by norm_num)
  have h₂' := tie_lower hu ha h₂ h₄ hp hv hv'
  rw [dot_add_right, dot_comm v (kr k), dot_comm v U] at ho
  have hv₀ : |dot (kr k) v| ≤ 4 := by
    have hh := abs_dot_le U v
    rw [hv, sqrt_one, mul_one] at hh
    rw [show dot (kr k) v = -dot U v by linarith, abs_neg]
    exact hh.trans (half_norm hu h₄)
  have h₃ := transfer_abs h hv.le hv₀ (tie_mask hu ha h₄ p) h₄
  linarith [(abs_le.mp h₁).1, (abs_le.mp h₃).1, h.tiny]

end
end Halfspace.X
