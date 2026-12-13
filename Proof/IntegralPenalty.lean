module

public import Proof.IntegralCost

@[expose] public section

/-! The displacement from the optimizer pays for the quadratic variation
in the desired penalty. The remaining estimate decreases with n. -/
noncomputable section
namespace Zolotarev.Projection
open Real Set MeasureTheory Central BerryEsseen Bridge
variable {n : ℕ} {u p v w d L : ℝ} {mode : Bool} {J W : Box}
open Zolotarev.Uniform (target)
variable {m : ℕ} {a b t q : ℝ}

def adjustMax (m : ℕ) (q : ℝ) :=
  min (0.14-2.05*m*q^2) (max (-2.05*m*q^2) (0.0743-m*(0.002381+0.545*q^2)))

lemma peak_close : peak ∈ Icc (0.41886:ℝ) 0.41887 := by
  have he := sq_sqrt (by norm_num : (0:ℝ) ≤ 10)
  unfold peak
  constructor <;> nlinarith [sqrt_nonneg (10:ℝ)]

lemma optimum_floor : 1.025 ≤ optimum := by
  have he : 3.15 ≤ √10 := le_sqrt_of_sq_le (by norm_num)
  unfold optimum
  linarith

lemma shift_sq (p : ℝ) :
    (p-0.419)^2 ≤ 1.01*(p-peak)^2+0.000002 := by
  have he : (peak-0.419)^2 ≤ 0.00014^2 := by nlinarith only [peak_close.1,peak_close.2]
  linarith only [he,sq_nonneg ((p-peak)-100*(peak-0.419))]

lemma adjust_max (hn : m ≤ n) (hq : q^2 ≤ (p-peak)^2) :
    adjustment n p ≤ adjustMax m q := by
  have hn' : (m:ℝ) ≤ n := by exact_mod_cast hn
  have hk : 2.05*n*(p-peak)^2 ≤ 2*optimum*n*(p-peak)^2 := by
    linarith only [mul_le_mul_of_nonneg_right optimum_floor
      (show 0 ≤ (n:ℝ)*(p-peak)^2 by positivity)]
  have he := mul_le_mul hn' hq (sq_nonneg _) (Nat.cast_nonneg (α := ℝ) n)
  unfold adjustment adjustMax penalty
  refine le_min ?_ ?_
  · linarith only [hk,he,min_le_left (0.14:ℝ) (max 0 (0.0743-0.149*n*budget p))]
  apply le_trans (sub_le_sub (min_le_right _ _) le_rfl)
  rw [sub_le_iff_le_add]
  apply max_le
  · apply le_trans _ (add_le_add_left (le_max_left _ _) _)
    linarith only [hk,he]
  · apply le_trans _ (add_le_add_left (le_max_right _ _) _)
    unfold budget
    linarith only [hk,he,hn',Nat.cast_nonneg (α := ℝ) n,
      mul_le_mul_of_nonneg_left (shift_sq p) (Nat.cast_nonneg (α := ℝ) n),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (p-peak))]

end Zolotarev.Projection
