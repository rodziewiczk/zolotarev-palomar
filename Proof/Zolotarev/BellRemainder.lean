module

public import Proof.Zolotarev.Bell

@[expose] public section

/-!
The extra sign for a negative upper-ray observation is obtained from
a polynomial Taylor comparison. Its expectation uses only the first
two moments of the independent shift.
-/

noncomputable section
namespace Zolotarev.Cut

open Real Set MeasureTheory

def bellError (F : ℝ → ℝ) (r v x u : ℝ) :=
  remain (smooth F r v) (gradient r v) (curve r v) x u

def bellLoss (m r x u : ℝ) :=
  -u^3/6+(u^3/6)*(3/(2*m^2))*((x-r)^2-(x-r)*u/2+u^2/10)

variable {F : ℝ → ℝ} {r v m u R S : ℝ}

theorem Bell.error_abs (hf : Bell F) (hv : 0 < v) (r x u : ℝ) :
    |bellError F r v x u| ≤ |u|^3/6 :=
  (hf.triple hv r).absolute (jerk_bound hv r) x u

theorem Bell.error_neg (hf : Bell F) (hm : 0 < m) (hv : m^2 ≤ v)
    (hu : 0 ≤ u) (r x : ℝ) :
    bellError F r v x (-u) ≤ bellLoss m r x u := by
  have hv' : 0 < v := lt_of_lt_of_le (by positivity) hv
  let c := 3/(2*m^2)
  have he (z : ℝ) :
      1-c*(x-r)^2+(-2*c*(x-r))*z+(-c)*z^2 ≤ jerk r v (x+z) := by
    refine le_trans ?_ (jerk_lower hv' _ _)
    rw [show 1-c*(x-r)^2+(-2*c*(x-r))*z+(-c)*z^2 =
        1-3*((x+z-r)^2/(2*m^2)) by unfold c; ring]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by gcongr))
      (by norm_num)) _
  have hh := ((hf.triple hv' r).shift x).compare he (neg_nonpos.mpr hu)
  simp only [add_zero] at hh
  unfold c at hh
  unfold bellError remain bellLoss
  linarith

/-- A positive threshold is allowed if the radius also covers its
unit translate. This costs a bounded amount at large sample sizes. -/
lemma shift_loss {r u R : ℝ} (hr : r ∈ Icc (-R) (max 0 (R-1))) (hR : 2/5 ≤ R)
    (hu : u ∈ Icc (0:ℝ) 1) : r^2+r*u/2+u^2/10 ≤ R^2 := by
  by_cases hs : 0 < r
  · have hh : r ≤ R-1 := (le_max_iff.mp hr.2).resolve_left hs.not_ge
    have ht := pow_le_pow_left₀ (by linarith : 0 ≤ r+1) (show r+1 ≤ R by linarith) 2
    nlinarith [mul_le_mul_of_nonneg_left hu.2 hs.le,hu.1,hu.2]
  have hr : r ∈ Icc (-R) 0 := ⟨hr.1,le_of_not_gt hs⟩
  have he : u^2/10 ≤ R*u/2 := by
    nlinarith [hu.1,hu.2]
  have hh : r^2 ≤ -R*r := by nlinarith [hr.1,hr.2]
  rcases le_total (u/2) R with h|h
  · nlinarith [mul_le_mul_of_nonpos_right hr.1 (sub_nonpos.mpr h)]
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg hr.2 (sub_nonneg.mpr h),hu.1,hu.2]

end Zolotarev.Cut
