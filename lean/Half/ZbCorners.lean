import Half.ZInterface

/-! # Opposite corners of a square with integral vertices -/

namespace Halfspace.Z
open Real Finset X

variable {n : ℕ} {k : Fin n → ℤ}

/-- Round down, except possibly at one odd coordinate to make the sum even. -/
lemma corner_choice (k : Fin n → ℤ) :
    ∃ u : Fin n → ℤ, ((∑ i, u i) % 2 = 0 ∨ (odds k).card = 0) ∧
      ∀ i, u i = k i / 2 ∨ (k i % 2 = 1 ∧ u i = k i / 2 + 1) := by
  by_cases hz : (odds k).card = 0
  · exact ⟨fun i => k i / 2, Or.inr hz, fun _ => Or.inl rfl⟩
  by_cases hp : (∑ i, k i / 2) % 2 = 0
  · exact ⟨fun i => k i / 2, Or.inl hp, fun _ => Or.inl rfl⟩
  obtain ⟨j, hj⟩ := card_pos.mp (Nat.pos_of_ne_zero hz)
  refine ⟨fun i => k i / 2 + if i = j then 1 else 0, Or.inl ?_, fun i => ?_⟩
  · rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _)]
    omega
  · by_cases hi : i = j
    · subst i
      exact Or.inr ⟨(mem_filter.mp hj).2, by simp⟩
    · exact Or.inl (by simp [hi])

lemma corner_norm {u : Fin n → ℤ}
    (hu : ∀ i, u i = k i / 2 ∨ (k i % 2 = 1 ∧ u i = k i / 2 + 1)) :
    dot (kr u - kr (k - u)) (kr u - kr (k - u)) = (odds k).card := by
  rw [dot_self_eq]
  have he (i) : ((kr u - kr (k - u)) i) ^ 2 = if k i % 2 = 1 then (1:ℝ) else 0 := by
    have hi := hu i
    simp only [Pi.sub_apply, kr, ← Int.cast_sub]
    split_ifs with hp
    · have hh : u i - (k i - u i) = 1 ∨ u i - (k i - u i) = -1 := by omega
      rcases hh with hh | hh <;> rw [hh] <;> norm_num
    · rw [show u i - (k i - u i) = 0 by omega]
      norm_num
  simp only [he]
  simp [odds]

theorem corners {x : Fin n → ℝ} {k : Fin n → ℤ}
    (hn : ∀ i, 0 ≤ k i) (hp : (∑ i, k i) % 2 = 0) (ho : (odds k).card < 4)
    (he : √(dot ((2:ℝ) • x - kr k) ((2:ℝ) • x - kr k)) ≤ 0.58) :
    ∃ l : Fin n → ℤ, (∀ i, 0 ≤ l i) ∧
      (((∑ i, l i) % 2 = 0 ∧ √(dot (x - kr l) (x - kr l)) ≤ 0.82) ∨
       ((∑ i, l i) % 2 = 1 ∧ √(dot (x - kr l) (x - kr l)) ≤ 0.29)) := by
  have hs : (∑ i, k i) = 2 * (∑ i, k i / 2) + (odds k).card := by
    have h1 : ((odds k).card : ℤ) = ∑ i, if k i % 2 = 1 then (1:ℤ) else 0 := by simp [odds]
    rw [h1, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by split_ifs <;> omega
  have hc : (odds k).card ≤ 2 := by omega
  obtain ⟨u, hu, hround⟩ := corner_choice k
  let v := k - u
  have hv : (∑ i, v i) = (∑ i, k i) - ∑ i, u i := by simp [v, sum_sub_distrib]
  have hpos (i) : 0 ≤ u i ∧ 0 ≤ v i := by
    have hi := hn i
    have hi' := hround i
    change 0 ≤ u i ∧ 0 ≤ k i - u i
    omega
  have hsum : 2 * dot (x - kr u) (x - kr u) + 2 * dot (x - kr v) (x - kr v) =
      dot ((2:ℝ) • x - kr k) ((2:ℝ) • x - kr k) + (odds k).card := by
    rw [← corner_norm hround, dot_self_eq, dot_self_eq, dot_self_eq, dot_self_eq,
      mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [v, Pi.sub_apply, kr, Int.cast_sub, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨l, hl, hlp, hle⟩ : ∃ l : Fin n → ℤ, (∀ i, 0 ≤ l i) ∧
      ((∑ i, l i) % 2 = 0 ∨ (odds k).card = 0) ∧
      4 * dot (x - kr l) (x - kr l) ≤ (0.58 : ℝ) ^ 2 + (odds k).card := by
    rw [sqrt_le_left (by norm_num)] at he
    rcases le_total (dot (x - kr u) (x - kr u)) (dot (x - kr v) (x - kr v)) with h | h
    · exact ⟨u, fun i => (hpos i).1, hu, by linarith⟩
    · exact ⟨v, fun i => (hpos i).2, by omega, by linarith⟩
  refine ⟨l, hl, ?_⟩
  by_cases h : (∑ i, l i) % 2 = 0
  · refine Or.inl ⟨h, (sqrt_le_left (by norm_num)).mpr ?_⟩
    linarith [show ((odds k).card : ℝ) ≤ 2 by exact_mod_cast hc]
  · refine Or.inr ⟨by omega, (sqrt_le_left (by norm_num)).mpr ?_⟩
    rw [hlp.resolve_left h, Nat.cast_zero] at hle
    linarith

end Halfspace.Z
