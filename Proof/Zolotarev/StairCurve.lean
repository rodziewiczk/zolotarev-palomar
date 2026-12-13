module

public import Proof.Zolotarev.StairPrice

@[expose] public section

/-!
Series representation and shape of the elementary price function.
The chord inequality survives clipping at 1/4.
-/

noncomputable section
namespace Zolotarev.Cut

open Set

variable {B J x y a b r w : ℝ}

theorem staircase_series (hx : 0 < x) (u : ℝ) :
    staircase x u = ∑' i : ℕ, max (u-(2*i+1)*x) 0 := by
  obtain ⟨m,hm⟩ := exists_nat_gt (u/x)
  have he : Summable (fun i : ℕ => slope x i u) := by
    refine summable_of_ne_finset_zero (s := Finset.range m) ?_
    intro i hi
    have hu : (m:ℝ) ≤ i := Nat.cast_le.mpr (le_of_not_gt (fun hl => hi (Finset.mem_range.mpr hl)))
    unfold slope
    exact max_eq_right (by nlinarith [(div_lt_iff₀ hx).mp hm])
  refine le_antisymm ?_ (he.tsum_le_of_sum_range_le (partial_le_staircase hx u))
  apply ciSup_le
  intro j
  refine le_trans ?_ (he.sum_le_tsum (Finset.range j) (fun _ _ => le_max_right _ _))
  have hh (i : ℕ) : piece x (i+1) u - piece x i u ≤ slope x i u := by
    rw [piece_succ,add_sub_cancel_left]
    exact le_max_left _ _
  have hu := Finset.sum_le_sum (s := Finset.range j) (fun i _ => hh i)
  rw [Finset.sum_range_sub (fun i => piece x i u)] at hu
  simpa [piece,slope] using hu

lemma price_increases (hB : B ∈ Icc (0:ℝ) 1) (hJ : 1/2 ≤ J)
    (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1/4) :
    stairPrice B J x ≤ stairPrice B J y := by
  have hJ' : 0 < J := by linarith
  have hy' : 0 < y := hx.trans_le hxy
  have hu : 4*B*y^2 ≤ J := by
    have hh := mul_le_mul hB.2 (pow_le_pow_left₀ hy'.le hy 2) (sq_nonneg y) zero_le_one
    linarith
  have ha : 0 ≤ 1-4*B*y^2/J := sub_nonneg.mpr ((div_le_iff₀ hJ').mpr (by linarith))
  have hb : 1-4*B*y^2/J ≤ 1-4*B*x^2/J := by have := hB.1; gcongr
  rw [stairPrice_eq hx hJ',stairPrice_eq hy' hJ',neg_div,neg_div,neg_mul,neg_mul,neg_le_neg_iff]
  exact mul_le_mul (by gcongr) (pow_le_pow_left₀ ha hb 2) (sq_nonneg _) (by positivity)

lemma price_chord (hJ : 0 < J) (B : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hw : w ∈ Icc (0:ℝ) 1) :
    (1-w)*stairPrice B J x + w*stairPrice B J y ≤ stairPrice B J ((1-w)*x+w*y) := by
  let z := (1-w)*x+w*y
  have hw₀ := hw.1
  have hw₁ := sub_nonneg.mpr hw.2
  have hz : 0 < z := by
    rcases hw₀.eq_or_lt with h|h
    · simp [z,← h,hx]
    · unfold z; positivity
  have hc : z^3 ≤ (1-w)*x^3+w*y^3 := by
    have hh : 0 ≤ w*(1-w)*(x-y)^2*(x+y+z) := by positivity
    unfold z at hh ⊢
    linarith
  have hi : 1/z ≤ (1-w)/x+w/y := by
    field_simp
    have hh : 0 ≤ w*(1-w)*(x-y)^2 := by positivity
    unfold z
    linarith
  change _ ≤ stairPrice B J z
  have he : (1-w)*x+w*y=z := rfl
  unfold stairPrice
  rw [show J/(4*z) = J/4/z by field_simp]
  linear_combination 4*B^2/J * hc + (J/4)*hi + (2*B)*he

def clipped (x : ℝ) := min x (1/4)

theorem clipped_chord (hB : B ∈ Icc (0:ℝ) 1) (hJ : 1/2 ≤ J)
    (hx : 0 < x) (hy : 0 < y) (hw : w ∈ Icc (0:ℝ) 1) :
    (1-w)*stairPrice B J (clipped x) + w*stairPrice B J (clipped y) ≤
      stairPrice B J (clipped ((1-w)*x+w*y)) := by
  have ha : 0 < clipped x := by unfold clipped; positivity
  have hb : 0 < clipped y := by unfold clipped; positivity
  have hw₀ := hw.1
  have hw₁ := sub_nonneg.mpr hw.2
  refine (price_chord (by linarith : 0 < J) B ha hb hw).trans
    (price_increases hB hJ ?_ ?_ (min_le_right _ _))
  · rcases hw₀.eq_or_lt with h|h
    · simp [← h,ha]
    · positivity
  · apply le_min
    · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hw₁)
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hw₀)
    · have hh := add_le_add (mul_le_mul_of_nonneg_left (min_le_right x (1/4)) hw₁)
        (mul_le_mul_of_nonneg_left (min_le_right y (1/4)) hw₀)
      unfold clipped
      linarith

end Zolotarev.Cut
