import Half.YaTransport

/-! # An extra sign for the constant coefficient and the threshold -/

namespace Halfspace.Y
open Real Finset Filter
variable {m : ℕ}

lemma remove_ties (a : Fin m → ℝ) (s b : ℝ) (hb : b = 1 ∨ b = -1) :
    ∃ t, (∀ x, lin a x ≠ t) ∧
      ∀ x, (if lin a x = s then b else Real.sign (lin a x - s)) = Real.sign (lin a x - t) := by
  -- a shift of `s` smaller than all distances
  obtain ⟨τ, hτ, hτ'⟩ : ∃ τ > 0, ∀ x : Cube m, lin a x ≠ s → τ < |lin a x - s| := by
    have : ∀ᶠ τ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ x : Cube m, lin a x ≠ s → τ < |lin a x - s| := by
      rw [eventually_all]
      intro x
      by_cases hx : lin a x = s
      · exact Eventually.of_forall fun τ h => absurd hx h
      · filter_upwards [Ioo_mem_nhdsGT (abs_pos.2 (sub_ne_zero.2 hx))] with τ hτ _ using hτ.2
    obtain ⟨τ, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨τ, h2, h1⟩
  have hf : ∀ x, (if lin a x = s then b else Real.sign (lin a x - s)) = Real.sign (lin a x - (s - b * τ)) := fun x => by
    have e : lin a x - (s - b * τ) = (lin a x - s) + b * τ := by ring
    rw [e]
    split_ifs with hx
    · rw [hx, sub_self, zero_add]
      rcases hb with rfl | rfl
      · rw [Real.sign_of_pos (by linarith)]
      · rw [Real.sign_of_neg (by linarith)]
    · have h1 := hτ' x hx
      rcases lt_or_gt_of_ne (sub_ne_zero.2 hx) with h2 | h2
      · rw [abs_of_neg h2] at h1
        rw [Real.sign_of_neg h2, Real.sign_of_neg (by rcases hb with rfl | rfl <;> linarith)]
      · rw [abs_of_pos h2] at h1
        rw [Real.sign_of_pos h2, Real.sign_of_pos (by rcases hb with rfl | rfl <;> linarith)]
  have hne : ∀ x, lin a x ≠ s - b * τ := fun x hx => by
    by_cases h0 : lin a x = s
    · rw [h0] at hx
      have : b * τ = 0 := by linarith
      rcases mul_eq_zero.1 this with h1 | h1
      · rcases hb with h2 | h2 <;> rw [h2] at h1 <;> norm_num at h1
      · linarith
    · have h1 := hτ' x h0
      rw [hx, show s - b * τ - s = -(b * τ) by ring, abs_neg, abs_mul, abs_of_pos hτ] at h1
      rcases hb with h2 | h2 <;> rw [h2] at h1 <;> norm_num at h1
  exact ⟨_, hne, hf⟩

lemma prepend (a : Fin m → ℝ) (r : ℝ) (x : Cube (m+1)) :
    lin (Fin.cons r a) x = r * sg (x 0) + lin a (Fin.tail x) := by
  have := lin_cons (Fin.cons r a) (x 0) (Fin.tail x)
  rw [Fin.cons_self_tail] at this
  simpa using this

theorem affine (hs : ∀ n, Even n → 0 < n → SliceBound n)
    (a : Fin m → ℝ) (s b : ℝ) (k : Option (Fin m) → ℝ)
    (hb : b = 1 ∨ b = -1)
    (hk : ∀ i, k i = 0 ∨ k i = 1 ∨ k i = -1)
    (hne : ∃ i, k i ≠ 0)
    (agree : ∀ x : Cube m,
      let K := k none + lin (fun i => k (some i)) x
      let f := if lin a x = s then b else Real.sign (lin a x - s)
      K ≠ 0 → f = Real.sign K) :
    let f : Cube m → ℝ := fun x => if lin a x = s then b else Real.sign (lin a x - s)
    2 / π < (Ex f)^2 + ∑ i, (Ex fun x => f x * sg (x i))^2 := by
  obtain ⟨t, ht, he⟩ := remove_ties a s b hb
  intro f
  have hf : f = fun x => Real.sign (lin a x - t) := funext he
  rw [hf, ← W_cons]
  let v : Fin m → ℝ := fun i => k (some i)
  let u : Fin (m+1) → ℝ := Fin.cons (k none) v
  have h1 : ∀ i, u i = 0 ∨ u i = 1 ∨ u i = -1 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [u] using hk none
    · simpa [u, v] using hk (some j)
  have h2 : ∃ i, u i ≠ 0 := by
    obtain ⟨i, hi⟩ := hne
    cases i with
    | none => exact ⟨0, by simpa [u] using hi⟩
    | some i => exact ⟨i.succ, by simpa [u, v] using hi⟩
  have h3 (x : Cube m) (hx : k none + lin v x ≠ 0) :
      Real.sign (lin a x - t) = Real.sign (k none + lin v x) := (he x).symm.trans (agree x hx)
  refine homogeneous_flat hs _ u h1 h2 ?_ ?_
  · intro x
    rw [prepend]
    cases x 0
    · have hh := ht (neg (Fin.tail x))
      rw [lin_neg] at hh
      simp only [sg, Bool.false_eq_true, ↓reduceIte]
      intro hx; apply hh; linarith
    · have hh := ht (Fin.tail x)
      simp only [sg, ↓reduceIte]
      intro hx; apply hh; linarith
  · intro x
    unfold u
    rw [prepend, prepend]
    cases x 0
    · simp only [sg, Bool.false_eq_true, ↓reduceIte]
      intro hx
      have h4 := h3 (neg (Fin.tail x)) (by rw [lin_neg]; intro h; apply hx; linarith)
      rw [lin_neg, lin_neg] at h4
      rw [show -t * -1 + lin a (Fin.tail x) = -(-lin a (Fin.tail x) - t) by ring,
        show k none * -1 + lin v (Fin.tail x) = -(k none + -lin v (Fin.tail x)) by ring,
        Real.sign_neg, Real.sign_neg, h4]
    · simp only [sg, ↓reduceIte, mul_one]
      rw [show -t + lin a (Fin.tail x) = lin a (Fin.tail x) - t by ring]
      exact h3 _

end Halfspace.Y
