module

public import Proof.Zolotarev.BellHeat
public import Proof.Zolotarev.BellShift

@[expose] public section

/-!
The gain for a negative upper-ray observation survives convolution
with the remaining Gaussian variance. The same variance is deducted
from the second moment budget of the existing shift.
-/

noncomputable section
namespace Zolotarev.Cut

open Real Set MeasureTheory ProbabilityTheory

variable {F : ℝ → ℝ} {r v m u R S : ℝ} {Ω : Type*}
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a b : Ω → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

variable {w : ℝ}

lemma attenuate_mem (hv : 0 < v) (hw : v ≤ w) :
    attenuate v w ∈ Icc (0:ℝ) 1 := by
  have hw' := hv.trans_le hw
  have he : 0 < scales w := by unfold scales; positivity
  exact ⟨div_nonneg (scale_nonneg _) he.le,(div_le_iff₀ he).mpr (by
    rw [one_mul]
    exact pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt hw) 3)⟩

lemma attenuation_loss (hm : 0 < m) (hv : m^2 ≤ v) (hw : v ≤ w) :
    1-attenuate v w ≤ 3*(w-v)/(2*m^2) := by
  have hv' : 0 < v := lt_of_lt_of_le (by positivity) hv
  have hw' := hv'.trans_le hw
  have hs : m ≤ √v := le_sqrt_of_sq_le hv
  have ht := sqrt_le_sqrt hw
  have hr := sqrt_pos.mpr hw'
  let q := √v/√w
  have hq : 0 ≤ q := div_nonneg (sqrt_nonneg _) hr.le
  have hh : q ≤ 1 := (div_le_iff₀ hr).mpr (by simpa)
  have he : 1-q ≤ (w-v)/(2*m^2) := by
    have hu : 2*m^2 ≤ √w*(√w+√v) := by nlinarith
    have ha := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hh)
    rw [le_div_iff₀ (by positivity)]
    refine ha.trans ?_
    unfold q
    field_simp
    nlinarith [sq_sqrt hv'.le,sq_sqrt hw'.le]
  have hi : attenuate v w = q^3 := by unfold attenuate scales q; rw [div_pow]
  rw [hi]
  have hl : 1-q^3 ≤ 3*(1-q) := by nlinarith [mul_nonneg (sq_nonneg (q-1)) (by linarith : 0 ≤ q+2)]
  exact hl.trans (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left he (by norm_num))

lemma attenuation_gain (hm : 0 < m) (hv : m^2 ≤ v) (hw : v ≤ w)
    (hs : w-v ≤ S) (hg : 2/5 ≤ 1-3*(R^2+S)/(2*m^2)) :
    2/5 ≤ attenuate v w*(1-3*(R^2+(S-(w-v)))/(2*m^2)) := by
  have hh := (attenuate_mem (lt_of_lt_of_le (by positivity) hv) hw).2
  have hu : 0 ≤ 3*(R^2+(S-(w-v)))/(2*m^2) := by
    have := sub_nonneg.mpr hs
    positivity
  linear_combination hg + attenuation_loss hm hv hw +
    mul_nonneg (sub_nonneg.mpr hh) hu

theorem Bell.attenuated_neg (hf : Bell F) (ha : Measurable a) (hi : MemLp a 2 μ)
    (hc : (∫ ω, a ω ∂μ)=0) (hs : (∫ ω, a ω^2 ∂μ)+(w-v) ≤ S)
    (hm : 0 < m) (hv : m^2 ≤ v) (hw : v ≤ w) (hr : r ∈ Icc (-R) (max 0 (R-1))) (hR : 2/5 ≤ R)
    (hu : u ∈ Icc (0:ℝ) 1) (hgain : 2/5 ≤ 1-3*(R^2+S)/(2*m^2)) :
    attenuate v w*(∫ ω, bellError F r w (a ω) (-u) ∂μ) ≤ -(2/5)*(u^3/6) := by
  have hv' : 0 < v := lt_of_lt_of_le (by positivity) hv
  have he := (attenuate_mem hv' hw).1
  obtain ⟨hj,hj'⟩ := mean_bellLoss hi hc m r u
  have hb := integral_mono (hf.int_error ha (hv'.trans_le hw) r (-u))
    hj (fun ω => hf.error_neg hm (hv.trans hw) hu.1 r (a ω))
  rw [hj'] at hb
  have hi' : 0 ≤ (∫ ω, a ω^2 ∂μ) := integral_nonneg (fun _ => sq_nonneg _)
  have hg := attenuation_gain hm hv hw (show w-v ≤ S by linarith) hgain
  have hh : (∫ ω, a ω^2 ∂μ)+r^2+r*u/2+u^2/10 ≤ R^2+(S-(w-v)) := by
    linarith [shift_loss hr hR hu]
  have hu' := hu.1
  refine (mul_le_mul_of_nonneg_left hb he).trans ?_
  linear_combination
    mul_le_mul_of_nonneg_left hh (show 0 ≤ attenuate v w*(u^3/6)*(3/(2*m^2)) by positivity) +
    mul_le_mul_of_nonneg_right hg (show 0 ≤ u^3/6 by positivity)

end Zolotarev.Cut
