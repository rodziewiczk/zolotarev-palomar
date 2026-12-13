module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Convexity at the endpoints of the squared angle. At zero only a
derivative is needed. The other end costs a single square root. -/
namespace Zolotarev.Projection
open Real

variable {A a b U Z Y u : ℝ}

lemma cone_line (hA : 0 ≤ A) (h₀ : b^2 ≤ 2*A*(U-a))
    (h₁ : √((A+Z*a)^2+Z*b^2) ≤ A+Z*U) (hz : 0 < Z)
    (hy : Y ∈ Set.Icc (0:ℝ) Z) :
    √((A+Y*a)^2+Y*b^2) ≤ A+Y*U := by
  have ha : 0 ≤ A+Z*U := (sqrt_nonneg _).trans h₁
  have hs := (sqrt_le_iff.mp h₁).2
  have he : b^2 ≤ 2*A*(U-a)+Z*(U^2-a^2) := by
    apply le_of_mul_le_mul_left _ hz
    linarith only [hs]
  have hx : b^2 ≤ 2*A*(U-a)+Y*(U^2-a^2) := by
    rcases le_total 0 (U^2-a^2) with h|h
    · exact h₀.trans (le_add_of_nonneg_right (mul_nonneg hy.1 h))
    · exact he.trans (add_le_add_right (mul_le_mul_of_nonpos_right hy.2 h) _)
  apply sqrt_le_iff.mpr
  constructor
  · rcases le_total 0 U with h|h
    · exact add_nonneg hA (mul_nonneg hy.1 h)
    · exact ha.trans (add_le_add_right (mul_le_mul_of_nonpos_right hy.2 h) _)
  · linarith only [mul_le_mul_of_nonneg_left hx hy.1]

lemma cone_lift (hA : 0 < A) (hu : A ≤ u) (hz : 0 < Z)
    (hy : Y ∈ Set.Icc (0:ℝ) Z) (h₀ : a + b^2/(2*A) ≤ U)
    (h₁ : (√((A+Z*a)^2+Z*b^2)-A)/Z ≤ U) :
    √((u+Y*a)^2+Y*b^2) ≤ u+Y*U := by
  have h : b^2 ≤ 2*A*(U-a) := by
    rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ (by positivity)] at h₀
    linarith only [h₀]
  have hl := le_trans (le_add_of_nonneg_right (by positivity)) h₀
  rw [div_le_iff₀ hz] at h₁
  have hc := sqrt_le_iff.mp (cone_line hA.le h (by linarith only [h₁]) hz hy)
  refine sqrt_le_iff.mpr ⟨by linarith only [hu,hc.1],?_⟩
  linarith only [hc.2,mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) hy.1) (sub_nonneg.mpr hl)]

end Zolotarev.Projection
