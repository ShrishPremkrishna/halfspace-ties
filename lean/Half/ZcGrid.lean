import Half.ZcSupport
import Half.ZcStein

/-! # Ten intervals for the normalized fourth moment -/

namespace Halfspace.Z
open Real Finset X
noncomputable section
variable {n : ℕ} {k : Fin n → ℤ} {d H T L a b M : ℝ} {v : Fin n → ℝ}

lemma Inner.max_fourth (h : Inner k 0 d) :
    d^4 ≤ (theta k - 1 + d^2) * z k ^ 2 := by
  obtain ⟨i, hi⟩ := h.attained
  have h1 := single_le_sum (s := univ) (f := fun j => kr k j ^ 4 - kr k j ^ 2)
    (fun j _ => (int_gap h.nn j).2) (mem_univ i)
  rw [sum_sub_distrib, ← theta_mul h.pos] at h1
  change kr k i ^ 4 - kr k i ^ 2 ≤ theta k * N k - N k at h1
  have he : z k ^ 2 * N k = 1 := by rw [z_sq h.pos, div_mul_cancel₀ _ h.pos.ne']
  rw [← hi]
  calc
    _ ≤ ((theta k * N k - N k) + kr k i ^ 2) * z k ^ 4 := by
      rw [mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by linear_combination (theta k - 1) * z k ^ 2 * he


lemma Inner.max_le (h : Inner k 0 d) (hb : theta k - 1 ≤ b)
    (hh : 0.00034 ≤ H) (hp : (b + H^2) * 0.00034^2 ≤ H^4) : d ≤ H := by
  have ht := h.toBase.theta_lower
  have hz := zpos h.pos
  have h1 := h.max_fourth.trans
    (mul_le_mul (add_le_add_left hb (d^2)) (pow_le_pow_left₀ hz.le h.small 2)
      (sq_nonneg _) (by linarith [sq_nonneg d]))
  by_contra! hd
  have hs : H^2 < d^2 := by nlinarith
  have hp' : 0 < d^2 + H^2 - 0.00034^2 := by nlinarith
  linarith only [h1,hp,mul_pos (sub_pos.mpr hs) hp']

lemma Inner.dense (h : Inner k 0 d) (hb : theta k - 1 ≤ b) (ht : 0 ≤ T)
    (ht' : 1 + b ≤ T^2) (hl : 0 < L) (hl' : 1 ≤ L^2 * (1-b/3-0.00001)) :
    Dense k T L := by
  have he := sum_le_sum (s := univ) fun i _ => (int_gap h.nn i).1
  rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, ← theta_mul h.pos] at he
  have h1 : ∑ i, (if k i = 1 then (1:ℝ) else 0) = (ones k).card := by simp [ones]
  rw [h1] at he
  change 3 * (N k - (ones k).card) ≤ theta k * N k - N k at he
  have hz := pow_le_pow_left₀ (zpos h.pos).le h.small 2
  rw [z_sq h.pos,div_le_iff₀ h.pos] at hz
  have hm : (1-b/3-0.00001) * N k ≤ (ones k).card - (45 : ℝ) := by
    linarith only [he,hz,h.pos,mul_le_mul_of_nonneg_right hb h.pos.le]
  refine ⟨h.pos,ht,hl,by linarith,?_⟩
  linarith only [mul_le_mul_of_nonneg_right hl' h.pos.le,mul_le_mul_of_nonneg_left hm (sq_nonneg L)]

def gain (a D e f : ℝ) := a/6 - 0.0003 - 1.42*D - e + 0.4*(0.35-D-2*f) - 0.04

/-- A row gives an upper bound M for the free mean. Rows with M below
the Khintchine bound need no estimates for the transverse test. -/
def Row (a b H T L M : ℝ) : Prop :=
  0.00034 ≤ H ∧ (b + H^2)*0.00034^2 ≤ H^4 ∧
  0 ≤ T ∧ 1+b ≤ T^2 ∧ 0 < L ∧ 1 ≤ L^2 * (1-b/3-0.00001) ∧
  0 < 1 - smoothCost T - gradCost H ∧
  0.25012 + 0.821^2/2 - a/12 + 0.821 * (corrCost H T + 34*jumpCost T L) <
    0.821 * (1 - smoothCost T - gradCost H) * M ∧
  (M ≤ 0.707 ∨
    (M ≤ 0.739 ∧ H < 0.017 ∧ errOne H T L < 0.06 ∧ errLin H T L < 0.1 ∧
      0.004 < gain a (corrCost H T) (errOne H T L) (errLin H T L)))

structure Reduced (k : Fin n → ℤ) (d : ℝ) (v : Fin n → ℝ) : Prop where
  small : d < 0.017
  mean : Ex (fun x => |lin v x|) < 0.739
  bounds : ∃ e f, Transfers k e f ∧ e < 0.06 ∧ f < 0.1 ∧
    0.004 < gain (theta k - 1) (corrCost d √(theta k)) e f

lemma reduce_row (h : Inner k 0 d) (hv : dot v v = 1) (ho : dot (kr k) v = 0)
    (hn : Necessary k d v) (ha : a ≤ theta k - 1) (hb : theta k - 1 ≤ b)
    (row : Row a b H T L M) : Reduced k d v := by
  obtain ⟨hh,hp,ht,ht',hl,hl',hpos,hm,hr⟩ := row
  have hd := h.max_le hb hh hp
  have he := h.dense hb ht ht' hl hl'
  have hc : corrCost d √(theta k) ≤ corrCost H T := by
    unfold corrCost
    have hH : 0 ≤ H := by linarith
    have hs : √(theta k) ≤ T := sqrt_le_iff.mpr ⟨ht,he.fourth⟩
    gcongr
  have hmean : Ex (fun x => |lin v x|) < M := by
    apply lt_of_mul_lt_mul_left _ hpos.le
    unfold Necessary at hn
    linarith only [h.mean he hd hv ho,hm,ha,hn,hc]
  rcases hr with hbad | ⟨hm',hd',h₁,h₂,h₃⟩
  · have hh' := szarek v
    rw [hv, sqrt_one] at hh'
    have hlower : 0.707 ≤ 1 / √2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    linarith only [hmean,hbad,hh',hlower]
  refine ⟨hd.trans_lt hd',hmean.trans_le hm',_,_,h.transfers he hd,h₁,h₂,?_⟩
  unfold gain at *
  linarith only [ha,hc,h₃]

lemma row0 : Row 0 0.02 0.0069426 1.0099505 1.0033552 0.739 := by
  norm_num [Row, gain, errOne, errLin, smoothCost, gradCost, maskCost, jumpCost, corrCost]

lemma row1 : Row 0.02 0.05 0.0087260 1.0246951 1.0084441 0.739 := by
  norm_num [Row, gain, errOne, errLin, smoothCost, gradCost, maskCost, jumpCost, corrCost]

lemma row2 : Row 0.05 0.10 0.0103747 1.0488089 1.0171006 0.739 := by
  norm_num [Row, gain, errOne, errLin, smoothCost, gradCost, maskCost, jumpCost, corrCost]

lemma row3 : Row 0.10 0.20 0.0123357 1.0954452 1.0351039 0.739 := by
  norm_num [Row, gain, errOne, errLin, smoothCost, gradCost, maskCost, jumpCost, corrCost]

lemma row4 : Row 0.20 0.40 0.0146681 1.1832160 1.0741786 0.739 := by
  norm_num [Row, gain, errOne, errLin, smoothCost, gradCost, maskCost, jumpCost, corrCost]

lemma row5 : Row 0.40 0.60 0.0162321 1.2649111 1.1180410 0.739 := by
  norm_num [Row, gain, errOne, errLin, smoothCost, gradCost, maskCost, jumpCost, corrCost]

lemma row6 : Row 0.60 0.80 0.0174420 1.3416408 1.1677564 0.707 := by
  norm_num [Row, gain, errOne, errLin, smoothCost, gradCost, maskCost, jumpCost, corrCost]

lemma row7 : Row 0.80 1.35 0.0198787 1.5329710 1.3484120 0.707 := by
  norm_num [Row, gain, errOne, errLin, smoothCost, gradCost, maskCost, jumpCost, corrCost]

lemma row8 : Row 1.35 2.30 0.0227102 1.8165903 2.0702411 0.707 := by
  norm_num [Row, gain, errOne, errLin, smoothCost, gradCost, maskCost, jumpCost, corrCost]

lemma row9 : Row 2.30 2.60 0.0234169 1.8973666 2.7387155 0.707 := by
  norm_num [Row, gain, errOne, errLin, smoothCost, gradCost, maskCost, jumpCost, corrCost]

lemma reduce_inner (h : Inner k 0 d) (hv : dot v v = 1) (ho : dot (kr k) v = 0)
    (hn : Necessary k d v) : Reduced k d v := by
  have ha : 0 ≤ theta k - 1 := sub_nonneg.mpr h.toBase.theta_lower
  rcases le_total (theta k - 1) 0.02 with hb | ha
  · exact reduce_row h hv ho hn ha hb row0
  rcases le_total (theta k - 1) 0.05 with hb | ha
  · exact reduce_row h hv ho hn ha hb row1
  rcases le_total (theta k - 1) 0.10 with hb | ha
  · exact reduce_row h hv ho hn ha hb row2
  rcases le_total (theta k - 1) 0.20 with hb | ha
  · exact reduce_row h hv ho hn ha hb row3
  rcases le_total (theta k - 1) 0.40 with hb | ha
  · exact reduce_row h hv ho hn ha hb row4
  rcases le_total (theta k - 1) 0.60 with hb | ha
  · exact reduce_row h hv ho hn ha hb row5
  rcases le_total (theta k - 1) 0.80 with hb | ha
  · exact reduce_row h hv ho hn ha hb row6
  rcases le_total (theta k - 1) 1.35 with hb | ha
  · exact reduce_row h hv ho hn ha hb row7
  rcases le_total (theta k - 1) 2.30 with hb | ha
  · exact reduce_row h hv ho hn ha hb row8
  exact reduce_row h hv ho hn ha (by linarith [h.flat]) row9

end
end Halfspace.Z
