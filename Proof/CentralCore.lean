module

public import Proof.CentralSignal

@[expose] public section

noncomputable section
namespace Zolotarev.Central
open MeasureTheory Set Real BerryEsseen Match Phase Frequency Bridge Seven.Comparison

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ} {u : ℝ}

def numerator (μ : Measure ℝ) (n : ℕ) (x u : ℝ) :=
  cos (u*x)*correction μ n u + excess μ/√n*(u^3/6)*gauss u

lemma cancel_weight (hm : Standard μ) (n : ℕ) (u y : ℝ) :
    weight μ * (y / (π*(step μ n*u))) = y/(π*ratio μ n*u) := by
  rw [step_ratio hm]
  have hw := weight_pos hm
  field_simp

lemma main_le (hm : Standard μ) (hn : 0 < n) (x : ℝ) (_hu : 0 < u) :
    weight μ * wave0 x u + numerator μ n x u/(π*ratio μ n*u) ≤ lead μ x u := by
  have hr := zero_lt_one.trans_le (rho_ge_one hm)
  have he : lead μ x u - (weight μ * wave0 x u + numerator μ n x u/(π*ratio μ n*u)) =
      excess μ * (1-cos (u*x)) * gauss u / (2*π*ρ μ) := by
    unfold lead weight numerator mainWave wave2 wave0 correction ratio length skew gauss
    simp only [mul_zero,cos_zero]
    field_simp
    ring
  rw [← sub_nonneg,he]
  have he' := hm.excess_nonneg
  have ha := sub_nonneg.mpr (cos_le_one (u*x))
  unfold gauss
  positivity

lemma inner_eq (hm : Standard μ) (hn : 0 < n) (x : ℝ) (hs : step μ n*u ∈ half) :
    spectrum μ n x u =
    weight μ * ((prawitzKernelK2 (step μ n*u) * turn (u*x)*sumWave μ n u).re -
      sin (u*x)*gauss u/(π*(step μ n*u)) + signal μ n x (1-step μ n*u)) := by
  have he : √n/ρ μ * (1/π) * (sin (u*x)/u * exp (-u^2/2)) =
      weight μ * (sin (u*x)*gauss u/(π*(step μ n*u))) := by
    rw [cancel_weight hm,ratio,gauss]
    have hr := zero_lt_one.trans_le (rho_ge_one hm)
    field_simp
  rw [spectrum,folded,indicator_of_mem hs,signal_eq hm hn,he]
  unfold weight
  ring

lemma extra_pole (hm : Standard μ) (hn : 0 < n) (hu : 0 < u) :
    ratio μ n ^2*(u^6+2*u^4)*wide u / (π*ratio μ n*u) ≤
    ratio μ n * (u^5+2*u^3) * wide u := by
  have hr := ratio_pos hm hn
  have hw : 0 < wide u := exp_pos _
  rw [div_le_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_left (show 1 ≤ π by linarith [pi_gt_d2])
    (show 0 ≤ ratio μ n ^2*(u^6+2*u^4)*wide u by positivity)
  linarith only [he]

end Zolotarev.Central
