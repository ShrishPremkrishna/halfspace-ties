import Half.Slices

/-! # Tools for the cases near a tie -/

namespace Halfspace

open Real Filter Topology Finset

/-- What holds along every sequence holds uniformly. -/
lemma eventually_forall_of_seq {α : ℕ → Type*} [∀ m, Nonempty (α m)] (P : ∀ m, α m → Prop)
    (h : ∀ a : ∀ m, α m, ∀ᶠ m in atTop, P m (a m)) : ∀ᶠ m in atTop, ∀ a, P m a := by
  classical
  let a : ∀ m, α m := fun m => if h : ∃ a, ¬ P m a then h.choose else Classical.arbitrary _
  filter_upwards [h a] with m hm b
  by_contra hb
  have h' : ∃ a, ¬ P m a := ⟨b, hb⟩
  have e : a m = h'.choose := by simp only [a]; rw [dite_eq_left h']
  exact h'.choose_spec (e ▸ hm)

/-! ### Functions of the signs on `A` -/

/-- `F` depends only on the signs on `A`. -/
def DepOn {n : ℕ} (A : Finset (Fin n)) (F : Cube n → ℝ) : Prop := ∀ x x' : Cube n, (∀ i ∈ A, x i = x' i) → F x = F x'

/-- The point with `true` exactly on `T`. -/
def qT {n : ℕ} (T : Finset (Fin n)) : Cube n := fun i => decide (i ∈ T)

lemma dep_expand {n : ℕ} {A : Finset (Fin n)} {F : Cube n → ℝ} (hF : DepOn A F) (x : Cube n) :
    F x = ∑ T ∈ A.powerset, F (qT T) * fixA A (qT T) x := by
  rw [Finset.sum_eq_single (A.filter fun i => x i = true)]
  · have h : ∀ i ∈ A, x i = qT (A.filter fun i => x i = true) i := fun i hi => by simp [qT, hi]
    have h1 : fixA A (qT (A.filter fun i => x i = true)) x = 1 := by unfold fixA; exact ite_eq_left h
    rw [h1, mul_one]; exact hF _ _ h
  · intro T hT hne
    have : fixA A (qT T) x = 0 := by
      unfold fixA
      refine ite_eq_right fun h => hne ?_
      ext i
      simp only [mem_filter]
      constructor
      · intro hi
        have hiA := mem_powerset.1 hT hi
        exact ⟨hiA, by rw [h i hiA]; simp [qT, hi]⟩
      · rintro ⟨hiA, hx⟩
        have := h i hiA
        rw [hx] at this
        simpa [qT] using this.symm
    rw [this, mul_zero]
  · intro h; exact absurd (mem_powerset.2 (filter_subset _ _)) h

variable {n : ℕ → ℕ}

/-- `h` is one of the functions for which the slices are known. -/
def Good (L : Lat n) (A : ∀ m, Finset (Fin (n m))) (h : ∀ m, Cube (n m) → ℝ) : Prop :=
  ∀ (j : ℤ), j % 2 = ((L.p : ℕ) : ℤ) → ∀ q : ∀ m, Cube (n m), Tendsto (fun m => slT L (fun _ => j) A q m (h m)) atTop (𝓝 0)

lemma Lat.const_small (L : Lat n) (j : ℤ) : Tendsto (fun m => ((fun _ => j) m : ℝ) / √(L.N m)) atTop (𝓝 0) := L.sqrtN_top.const_div_atTop _

lemma good_abs (L : Lat n) (v : ∀ m, Fin (n m) → ℝ) (hv : ∀ m, dot (v m) (v m) ≤ 1)
    (ho : Tendsto (fun m => dot (v m) (L.kr m) / √(L.N m)) atTop (𝓝 0)) {M : ℕ} {A : ∀ m, Finset (Fin (n m))} (hA : ∀ m, (A m).card ≤ M) :
    Good L A fun m x => |lin (v m) x| := fun j hj q => by
  simpa using slT_abs L v hv ho (fun _ => j) (fun _ => hj) (L.const_small j) (fun _ => 0) 0 (by simp) M A hA q

lemma good_id (L : Lat n) (v : ∀ m, Fin (n m) → ℝ) (hv : ∀ m, dot (v m) (v m) ≤ 1)
    (ho : Tendsto (fun m => dot (v m) (L.kr m) / √(L.N m)) atTop (𝓝 0)) {M : ℕ} {A : ∀ m, Finset (Fin (n m))} (hA : ∀ m, (A m).card ≤ M) :
    Good L A fun m x => lin (v m) x := fun j hj q => by
  simpa using slT_id L v hv ho (fun _ => j) (fun _ => hj) (L.const_small j) (fun _ => 0) 0 (by simp) M A hA q

lemma slT_dep (L : Lat n) (j : ℤ) (A : ∀ m, Finset (Fin (n m))) (m : ℕ) (h F : Cube (n m) → ℝ) (hF : DepOn (A m) F) :
    √(L.N m) * Ex (fun x => h x * (F x * (if lin (L.kr m) x = j then 1 else 0))) - k0 * Ex (fun x => h x * F x)
      = ∑ T ∈ (A m).powerset, F (qT T) * slT L (fun _ => j) A (fun m' => if e : m' = m then e ▸ qT T else fun _ => true) m h := by
  have e1 : ∀ x, h x * (F x * (if lin (L.kr m) x = j then 1 else 0))
      = ∑ T ∈ (A m).powerset, F (qT T) * (h x * fixA (A m) (qT T) x * (if lin (L.kr m) x = j then 1 else 0)) := fun x => by
    nth_rw 1 [dep_expand hF x]
    rw [sum_mul, mul_sum]; exact sum_congr rfl fun T _ => by ring
  have e2 : ∀ x, h x * F x = ∑ T ∈ (A m).powerset, F (qT T) * (h x * fixA (A m) (qT T) x) := fun x => by
    nth_rw 1 [dep_expand hF x]
    rw [mul_sum]; exact sum_congr rfl fun T _ => by ring
  rw [Ex_congr e1, Ex_congr e2, Ex_sum, Ex_sum, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun T _ => ?_
  rw [Ex_mul_left, Ex_mul_left]
  simp only [slT, dite_true]; ring

/-- The slices of `h` times a function of `j` and the signs on `A`. -/
theorem slice_dep (L : Lat n) {A : ∀ m, Finset (Fin (n m))} {M : ℕ} (hA : ∀ m, (A m).card ≤ M) {h : ∀ m, Cube (n m) → ℝ} (hh : Good L A h)
    (R : ℕ) (K : ℝ) (F : ∀ m, ℤ → Cube (n m) → ℝ) (hF1 : ∀ m j x, |F m j x| ≤ K) (hF2 : ∀ m j, DepOn (A m) (F m j)) : ∀ ε > 0, ∀ᶠ m in atTop,
    |√(L.N m) * Ex (fun x => h m x * ∑ j ∈ Icc (-(R : ℤ)) R, F m j x * (if lin (L.kr m) x = j then 1 else 0))
      - k0 * Ex (fun x => h m x * ∑ j ∈ (Icc (-(R : ℤ)) R).filter (fun j => j % 2 = ((L.p : ℕ) : ℤ)), F m j x)| ≤ ε := by
  intro ε hε
  have hK : 0 ≤ K := (abs_nonneg _).trans (hF1 0 0 fun _ => true)
  set δ := ε / ((2 * R + 1) * (2 ^ M * (K + 1))) with hδ
  have hδp : 0 < δ := by positivity
  have key : ∀ j ∈ Icc (-(R : ℤ)) R, ∀ᶠ m in atTop, j % 2 = ((L.p : ℕ) : ℤ) → ∀ q : Cube (n m),
      |slT L (fun _ => j) A (fun m' => if e : m' = m then e ▸ q else fun _ => true) m (h m)| ≤ δ := fun j _ => by
    by_cases hj : j % 2 = ((L.p : ℕ) : ℤ)
    · have := eventually_forall_of_seq (α := fun m => Cube (n m))
        (fun m q => |slT L (fun _ => j) A (fun m' => if e : m' = m then e ▸ q else fun _ => true) m (h m)| ≤ δ) fun q => by
          filter_upwards [(Metric.tendsto_nhds.1 (hh j hj q)) δ hδp] with m hm
          rw [Real.dist_eq, sub_zero] at hm
          have e : slT L (fun _ => j) A (fun m' => if e : m' = m then e ▸ q m else fun _ => true) m (h m) = slT L (fun _ => j) A q m (h m) := by
            simp only [slT, dite_true]
          rw [e]; exact hm.le
      exact this.mono fun m hm _ => hm
    · exact Eventually.of_forall fun m h => absurd h hj
  filter_upwards [(eventually_all_finset _).2 key] with m hm
  have hsplit : √(L.N m) * Ex (fun x => h m x * ∑ j ∈ Icc (-(R : ℤ)) R, F m j x * (if lin (L.kr m) x = j then 1 else 0))
      - k0 * Ex (fun x => h m x * ∑ j ∈ (Icc (-(R : ℤ)) R).filter (fun j => j % 2 = ((L.p : ℕ) : ℤ)), F m j x)
      = ∑ j ∈ Icc (-(R : ℤ)) R, (√(L.N m) * Ex (fun x => h m x * (F m j x * (if lin (L.kr m) x = j then 1 else 0)))
        - k0 * Ex (fun x => h m x * (if j % 2 = ((L.p : ℕ) : ℤ) then F m j x else 0))) := by
    simp only [sum_filter, mul_sum]
    rw [Ex_sum, Ex_sum, mul_sum, mul_sum, ← sum_sub_distrib]
  rw [hsplit]
  have hterm : ∀ j ∈ Icc (-(R : ℤ)) R, |√(L.N m) * Ex (fun x => h m x * (F m j x * (if lin (L.kr m) x = j then 1 else 0)))
        - k0 * Ex (fun x => h m x * (if j % 2 = ((L.p : ℕ) : ℤ) then F m j x else 0))| ≤ 2 ^ M * (K + 1) * δ := fun j hj => by
    by_cases hp : j % 2 = ((L.p : ℕ) : ℤ)
    · simp only [hp, ite_true]
      rw [slT_dep L j A m (h m) (F m j) (hF2 m j)]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (K + 1) * δ) fun T _ => ?_).trans ?_)
      · rw [abs_mul]
        exact mul_le_mul ((hF1 m j _).trans (by linarith)) (hm j hj hp _) (abs_nonneg _) (by positivity)
      · rw [sum_const, card_powerset, nsmul_eq_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        push_cast
        exact pow_le_pow_right₀ (by norm_num) (hA m)
    · have h0 : ∀ x, lin (L.kr m) x ≠ j := fun x hx => by
        obtain ⟨l, h1, h2⟩ := lin_int (L.k m) x |> fun ⟨l, hl⟩ => (⟨(∑ i, L.k m i) + 2 * l, by rw [hl]; push_cast; ring, by omega⟩ :
          ∃ l : ℤ, lin (fun i => ((L.k m i : ℤ) : ℝ)) x = l ∧ l % 2 = (∑ i, L.k m i) % 2)
        have h3 : (l : ℝ) = j := h1.symm.trans hx
        have h4 : l = j := by exact_mod_cast h3
        have := L.par m
        rw [h4, this] at h2; exact hp h2
      simp only [h0, hp, ite_false, mul_zero, Ex_const, sub_zero, abs_zero]
      positivity
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm).trans (le_of_eq ?_))
  rw [sum_const, Int.card_Icc, nsmul_eq_mul, hδ]
  have : (((R : ℤ) + 1 - -(R : ℤ)).toNat : ℝ) = 2 * R + 1 := by
    rw [show ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 by omega]; push_cast; ring
  rw [this]; field_simp

lemma good_one (L : Lat n) {M : ℕ} {A : ∀ m, Finset (Fin (n m))} (hA : ∀ m, (A m).card ≤ M) : Good L A fun _ _ => 1 := fun j hj q =>
  slT_one L (fun _ => 0) (by simp) (by simp) (fun _ => j) (fun _ => hj) (L.const_small j) M A hA q

/-- A linear form depends only on the signs on its support. -/
lemma lin_dep {n : ℕ} {A : Finset (Fin n)} {v : Fin n → ℝ} (hv : ∀ i ∉ A, v i = 0) {x x' : Cube n} (h : ∀ i ∈ A, x i = x' i) : lin v x = lin v x' := by
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ A
  · rw [h i hi]
  · rw [hv i hi, zero_mul, zero_mul]

/-- The value of the integer form picks one term. -/
lemma sum_pick (R : ℕ) (f : ℤ → ℝ) (l : ℤ) : ∑ j ∈ Icc (-(R : ℤ)) R, f j * (if (l : ℝ) = j then 1 else 0) = if |l| ≤ R then f l else 0 := by
  have : ∀ j : ℤ, f j * (if (l : ℝ) = j then 1 else 0) = if l = j then f j else 0 := fun j => by
    simp only [Int.cast_inj]; split_ifs <;> simp
  simp only [this, sum_ite_eq, mem_Icc, abs_le]

/-! ### The sum of the jumps of the sign -/

lemma jump (j y : ℤ) : (j + (y + 1)).sign - (j + y).sign = (if j = -y then 1 else 0) + (if j = -y - 1 then 1 else 0) := by
  rcases lt_trichotomy (j + y) 0 with h | h | h
  · rcases lt_or_eq_of_le (show j + (y + 1) ≤ 0 by omega) with h' | h'
    · rw [Int.sign_eq_neg_one_of_neg h, Int.sign_eq_neg_one_of_neg h', ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
    · rw [h', Int.sign_eq_neg_one_of_neg h, ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
  · rw [h, Int.sign_eq_one_of_pos (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]; rfl
  · rw [Int.sign_eq_one_of_pos h, Int.sign_eq_one_of_pos (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl

lemma sign_sum (p : ℤ) (hp : p = 0 ∨ p = 1) (R : ℕ) (y : ℤ) : |y| ≤ R →
    ∑ j ∈ (Icc (-(R : ℤ)) R).filter (fun j => j % 2 = p), ((j + y).sign - j.sign) = y := by
  have step : ∀ y : ℤ, -(R : ℤ) ≤ y → y + 1 ≤ R → ∑ j ∈ (Icc (-(R : ℤ)) R).filter (fun j => j % 2 = p), ((j + (y + 1)).sign - (j + y).sign) = 1 := by
    intro y h1 h2
    simp only [jump, sum_add_distrib, sum_ite_eq', mem_filter, mem_Icc]
    rcases hp with rfl | rfl <;> split_ifs <;> first | rfl | omega
  induction y using Int.induction_on with
  | zero => intro _; simp
  | succ i ih =>
    intro h
    have h' := abs_le.1 h
    have a1 := ih (abs_le.2 ⟨by omega, by omega⟩)
    have a2 := step i (by omega) (by omega)
    rw [sum_sub_distrib] at a1 a2 ⊢
    linarith
  | pred i ih =>
    intro h
    have h' := abs_le.1 h
    have a1 := ih (abs_le.2 ⟨by omega, by omega⟩)
    have a2 := step (-i - 1) (by omega) (by omega)
    rw [show (-(i : ℤ) - 1 + 1) = -i by ring] at a2
    rw [sum_sub_distrib] at a1 a2 ⊢
    linarith

/-! ### Summed moments -/

lemma lin_abs_le {n : ℕ} (k : Fin n → ℝ) (x : Cube n) : |lin k x| ≤ ∑ i, |k i| :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by rw [abs_mul, abs_sg, mul_one])

theorem Lat.sum_moment (B : ℝ) : ∃ C > 0, ∀ (n : ℕ → ℕ) (L : Lat n), L.B ≤ B → ∀ᶠ m in atTop, ∀ v : Fin (n m) → ℝ,
    dot v v ≤ 1 → √(L.N m) * Ex (fun x => exp |lin v x| / (1 + lin (L.kr m) x ^ 2)) ≤ C := by
  obtain ⟨C, hC⟩ := Lat.slice_moment B
  have hs : Summable fun j : ℤ => 1 / (1 + (j : ℝ) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
      ((summable_one_div_int_pow (p := 2)).2 (by norm_num) |>.add (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable)
    rcases eq_or_ne j 0 with rfl | h
    · simp
    · have : 0 < (j : ℝ) ^ 2 := by have : (j : ℝ) ≠ 0 := by exact_mod_cast h
                                   positivity
      simp only [h, ite_false, add_zero]
      gcongr; linarith
  refine ⟨(|C| + 1) * ((∑' j : ℤ, 1 / (1 + (j : ℝ) ^ 2)) + 1), by have : 0 ≤ ∑' j : ℤ, 1 / (1 + (j : ℝ) ^ 2) := tsum_nonneg fun j => by positivity
                                                                  positivity, fun n L hB => ?_⟩
  filter_upwards [hC n L hB] with m h v hv
  set R := ∑ i, |L.k m i| with hR
  have hval : ∀ x, exp |lin v x| / (1 + lin (L.kr m) x ^ 2)
      = ∑ j ∈ Icc (-R) R, 1 / (1 + (j : ℝ) ^ 2) * (exp |lin v x| * (if lin (L.kr m) x = j then 1 else 0)) := fun x => by
    obtain ⟨l, hl⟩ : ∃ l : ℤ, lin (L.kr m) x = l := by
      obtain ⟨l, hl⟩ := lin_int (L.k m) x
      exact ⟨(∑ i, L.k m i) + 2 * l, by change lin (fun i => ((L.k m i : ℤ) : ℝ)) x = _; rw [hl]; push_cast; ring⟩
    have hlR : |l| ≤ R := by
      have := lin_abs_le (L.kr m) x
      rw [hl] at this
      have e : ∑ i, |L.kr m i| = ((R : ℤ) : ℝ) := by rw [hR]; push_cast; rfl
      rw [e] at this
      exact_mod_cast this
    rw [Finset.sum_eq_single l]
    · rw [hl, ite_eq_left rfl]; ring
    · intro j _ hj
      rw [hl, ite_eq_right (by exact_mod_cast hj.symm)]; ring
    · intro h; exact absurd (mem_Icc.2 (abs_le.1 hlR)) h
  rw [Ex_congr hval, Ex_sum, mul_sum]
  calc _ = ∑ j ∈ Icc (-R) R, 1 / (1 + (j : ℝ) ^ 2) * (√(L.N m) * Ex fun x => exp |lin v x| * (if lin (L.kr m) x = j then 1 else 0)) :=
        sum_congr rfl fun j _ => by rw [Ex_mul_left]; ring
    _ ≤ ∑ j ∈ Icc (-R) R, 1 / (1 + (j : ℝ) ^ 2) * (|C| + 1) := by
        gcongr with j; exact (h v j hv).trans ((le_abs_self C).trans (by linarith))
    _ = (|C| + 1) * ∑ j ∈ Icc (-R) R, 1 / (1 + (j : ℝ) ^ 2) := by rw [← sum_mul, mul_comm]
    _ ≤ _ := by
        gcongr
        exact (hs.sum_le_tsum _ fun j _ => by positivity).trans (by linarith)

lemma sq_le_two_exp (y : ℝ) : |y| ^ 2 ≤ 2 * exp |y| := by
  have := pow_div_factorial_le_exp |y| (abs_nonneg y) 2
  rw [div_le_iff₀ (by positivity)] at this; norm_num [Nat.factorial] at this ⊢; linarith

lemma cube_le_six_exp (y : ℝ) : |y| ^ 3 ≤ 6 * exp |y| := by
  have := pow_div_factorial_le_exp |y| (abs_nonneg y) 3
  rw [div_le_iff₀ (by positivity)] at this; norm_num [Nat.factorial] at this ⊢; linarith

end Halfspace
