import Half.ZaInner
import Half.ZbCorners
import Half.ZcReference
import Half.ZcCounts
import Half.ZcResidual

/-! # From positive peaks to the homogeneous estimate -/

namespace Halfspace.Z
open Real Finset X
variable {n : ℕ} {a : Fin n → ℝ} {e : Fin n} {U T : ℝ}

lemma Early.finish (h : Early a e U) (hw : Local)
    (ht : 14 ≤ T) (ht' : T ≤ U) (hbig : ¬Small a T) : Target a := by
  have ref := h.reference
  by_contra hbad
  obtain ⟨s, hs, k, hp, he⟩ := ref.second (ref.away hw hbad) ht ht' hbig
  set r := s / π / 2
  have h2 : s / π = 2 * r := by unfold r; ring
  have hr : |π * r - U| ≤ 50 := by
    have heq : π * r = s / 2 := by unfold r; field_simp
    rw [heq, abs_le]
    rw [abs_le] at hs
    constructor <;> linarith
  have hr0 : 2950 ≤ 2 * r := by linarith [(ref.scale hr).1]
  rw [scale_err, h2, mul_comm (0.58 : ℝ), mul_le_mul_iff_right₀ pi_pos] at he
  obtain ⟨l, hn, hl, hd⟩ := abs_contact h.nn (by linarith) hp he
  apply hbad
  rcases lt_or_ge (odds l).card 4 with ho | ho
  · rw [mul_smul] at hd
    obtain ⟨m, hm, ⟨hm', hsize⟩ | ⟨hm', hsize⟩⟩ := corners hn hl ho hd
    · exact ref.single hw hr hm hm' hsize
    · exact ref.odd hw hr hm hm' hsize
  have hc : Contact a l (2 * r) 0.58 := ⟨h.unit, hn, hr0, by norm_num, hd⟩
  obtain ⟨hlo, htwo⟩ := ref.counts hr hc
  exact ref.doubled hw hr hc hl ho hlo htwo

theorem locate (hw : Local) : Goal := by
  intro n v hv hd hb hj hf
  obtain ⟨heq, hfree⟩ := reflect v
  let a : Fin n → ℝ := fun i => |v i|
  have ha0 (i) : 0 ≤ a i := abs_nonneg _
  have ha : ∑ i, a i ^ 2 = 1 := by simpa only [a, sq_abs] using hv
  have h4 : (∑ i, a i ^ 4) = ∑ i, v i ^ 4 := by
    exact sum_congr rfl fun i _ => by unfold a; rw [← abs_pow, abs_of_nonneg (by positivity)]
  rw [← heq, ← h4]
  rw [← h4] at hb
  obtain ⟨e, hord⟩ := hj
  have h : Normal a e := ⟨ha, ha0, hd, hord, hb, hfree hf⟩
  obtain ⟨A, hA, hmax, ⟨i, hi⟩, hlow, hhigh⟩ := exists_max a ha
  have hs : A ≤ 0.074 := by rw [← hi, abs_of_nonneg (ha0 i)]; exact hd i
  have hmax' (j) := (le_abs_self (a j)).trans (hmax j)
  by_cases ht : Small a (max 3000 (1 / A))
  · exact residual_gain h hA hmax' hs hlow hhigh ht
  have hp := (by positivity : 0 < A ^ 4).trans_le hlow
  obtain ⟨U, hU, he | hl⟩ := h.select hA hmax' hp ht
  · exact he.finish hw (le_max_of_le_left (by norm_num)) hU ht
  exact hl.finish hw

end Halfspace.Z
