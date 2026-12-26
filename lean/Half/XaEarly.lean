import Half.XaShift
import Half.XbTie

/-! # The early case, including the parity change for two halves -/

namespace Halfspace.X
open Real Finset

variable {n : ℕ} {k : Fin n → ℤ} {p : Fin 2} {d : ℝ} {w U : Fin n → ℝ} {A : Finset (Fin n)}

lemma pair_case (h : Narrow k 0 d) (he : Estimates k 0 d)
    (hu : IsHalf A U) (hA : A.card = 2) (hr : dot (w - U) (w - U) ≤ 0.074 ^ 2)
    (hf : ∀ x, lin (kr k + w) x ≠ 0) :
    0.005 ≤ N k * (W (kr k + w) / k0 ^ 2 - 1) := by
  obtain ⟨u, hp, heq⟩ := hu.pair hA
  have heq' : kr k + w = kr k + (1 / 2 : ℝ) • u + (w - U) := by rw [heq]; abel
  rw [heq'] at hf ⊢
  exact pair_gain tie_estimates h he hp (by norm_num) le_rfl (hr.trans (by norm_num)) hf

lemma shifted_pair (h : Early k p d w)
    (hc : ∀ (k : Fin n → ℤ) p d, Profile k p d → Estimates k p d)
    (ht : theta k ≤ 1.0025) (hd : d ≤ 0.0000081) (hp : p ≠ 0)
    (hu : IsHalf A U) (hA : A.card = 2) (hr : dot (w - U) (w - U) ≤ 0.074 ^ 2) :
    0.00001 ≤ N k * (W (kr k + w) / k0 ^ 2 - 1) := by
  obtain ⟨i, s, u, hs, hpair, hu'⟩ := shift_pair hu hA
  let V : Fin n → ℝ := Pi.single i (s : ℝ)
  let l : Fin n → ℤ := k + Pi.single i s
  have hv : dot V V = 1 := by
    rcases hs with rfl | rfl <;> simp [V, dot, Pi.single_apply]
  have he : kr l = kr k + V := by
    funext j
    by_cases h0 : j = i <;> simp [kr, l, V, h0]
  have hpar : (∑ j, l j) % 2 = 0 := by
    have hkp := h.par
    have hpp : (p : ℕ) = 1 := by omega
    rw [hpp] at hkp
    simp [l, Pi.single_apply, sum_add_distrib]
    omega
  have hn (j) : 0 ≤ l j := by
    by_contra! hj
    have hb : kr l j ≤ -1 := by unfold kr; exact_mod_cast (show l j ≤ -1 by omega)
    have hr' : (w - U) j ≤ 0.074 :=
      le_of_sq_le_sq ((sq_le_dot _ _).trans hr) (by norm_num)
    have h2 : ((1 / 2 : ℝ) • u) j ≤ 0.8 := by
      have hu2 := sq_le_dot u j
      rw [hpair.dot_self] at hu2
      rw [Pi.smul_apply, smul_eq_mul]
      nlinarith
    have h3 : kr l j + ((1 / 2 : ℝ) • u) j + (w - U) j = kr k j + w j := by
      rw [he, ← hu', Pi.add_apply, Pi.sub_apply, Pi.sub_apply]
      unfold V
      ring
    linarith [h.positive j]
  obtain ⟨hl, hsize⟩ := shifted_narrow h ht hd hv he hn hpar
  have e : kr k + w = kr l + (1 / 2 : ℝ) • u + (w - U) := by
    rw [he, ← hu']
    unfold V
    abel
  have hf := h.free
  rw [e] at hf ⊢
  have h1 := pair_gain tie_estimates hl (hc _ _ _ hl.toProfile) hpair (by norm_num) le_rfl
    (hr.trans (by norm_num)) hf
  generalize W (kr l + (1 / 2 : ℝ) • u + (w - U)) / k0 ^ 2 - 1 = x at h1 ⊢
  have hx : 0 ≤ x := by
    by_contra! hx
    linarith [mul_nonpos_of_nonneg_of_nonpos hl.pos.le hx.le]
  linarith [mul_le_mul_of_nonneg_right hsize hx]

theorem early (n : ℕ) : EarlyClaim n := by
  intro hc k p d w h hg
  by_contra! hl
  obtain ⟨ht, hd, hδ⟩ := near_flat h (hg (early_hinge h)) hl
  have hn := early_narrow h ht hd
  have he := hc _ _ _ h.toProfile
  rcases near_cases h.rounded h.nonzero h.size hδ with ⟨rfl, u, t, hu, ht0, ht1, hr⟩ |
    ⟨A, U, hu, ha, h₂, h₄, hr⟩
  · have eqn : kr k + w = kr k + t • u + (w - t • u) := by abel
    have hf := h.free
    rw [eqn] at hf hl
    have hr' : dot (w - t • u) (w - t • u) ≤ (0.15 * t) ^ 2 :=
      hr.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    linarith [pair_gain tie_estimates hn he hu ht0 ht1 hr' hf]
  rcases h₂.eq_or_lt with hA | hA
  · by_cases hp : p = 0
    · subst p
      linarith [pair_case hn he hu hA.symm hr h.free]
    exact hl.not_ge (shifted_pair h hc ht hd hp hu hA.symm hr)
  have eqn : kr k + w = kr k + U + (w - U) := by abel
  have hf := h.free
  rw [eqn] at hf hl
  linarith [halves_gain tie_estimates hn he hu ha hA h₄ hr hf]

end Halfspace.X
