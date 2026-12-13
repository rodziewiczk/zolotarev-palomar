module

public import Proof.ArcThird

@[expose] public section

/-! Tangent to B = 1/r - 2r in the coordinate x = 1/4 - r².
The remainder factors exactly, leaving a uniform quadratic reserve. -/

noncomputable section
namespace Zolotarev.Arc

open MeasureTheory Set Real BerryEsseen Seven.Direct Seven.Comparison
open Seven.Direct.Grid

variable {s x : ℝ} {a k : ℕ}


open Match Frequency Phase Band
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {H : ℝ}

def slope (c t : ℝ) := c*(1+2*t^2)/(2*t^3)
def base (c t : ℝ) := c*(1/t-2*t)-slope c t*(1/4-t^2)

theorem reserve {c t u z x : ℝ} (hc : 0.19 ≤ c) (ht : t ∈ Icc (0.48:ℝ) 0.5)
    (hu : 0 < u) (hv : u ≤ 1/2) (hx : u^2=1/4-x) (hz : z*u=1-2*u^2) :
    base c t + slope c t*x + 2*(x-(1/4-t^2))^2 ≤ c*z := by
  have hp : 0 < t := by linarith [ht.1]
  have he : c*z - (base c t + slope c t*x) =
      (t-u)^2*(c*(2*t+u+2*u*t^2)/(2*u*t^3)) := by
    rw [show z=(1-2*u^2)/u from (eq_div_iff hu.ne').mpr hz,
      show x=1/4-u^2 by linarith,base,slope]
    field_simp
    ring
  have hb : 2 ≤ c*(2*t+u+2*u*t^2)/(2*u*t^3) := by
    rw [le_div_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le ht.2 3) hu.le
    have hg := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2*t+u+2*u*t^2)
    linarith only [hh,hg,ht.1,hv,show 0 ≤ u*t^2 by positivity]
  have hh : (x-(1/4-t^2))^2 ≤ (t-u)^2 := by
    rw [show x-(1/4-t^2)=(t-u)*(t+u) by linarith,mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (by positivity)
      (by linarith [ht.2]))
  linarith only [he,hh,mul_le_mul_of_nonneg_left hb (sq_nonneg (t-u))]

theorem matched_reserve {c t : ℝ} (hm : Standard μ)
    (hc : 0.19 ≤ c) (ht : t ∈ Icc (0.48:ℝ) 0.5) :
    base c t + slope c t*(p μ-1/2)^2 + 2*((p μ-1/2)^2-(1/4-t^2))^2 ≤ c*B μ := by
  have hx : r μ ^ 2 = 1/4-(p μ-1/2)^2 := by
    rw [hm.r_sq,show q μ=1-p μ by linarith [hm.p_add_q]]
    ring
  exact reserve hc ht hm.r_pos (by nlinarith [sq_nonneg (p μ-1/2)]) hx
    (by nlinarith [binary_identity hm,hm.r_sq,congrArg (fun y : ℝ => y^2) hm.p_add_q])

end Zolotarev.Arc
