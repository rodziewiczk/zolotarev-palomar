module

public import Proof.CentralPole

@[expose] public section

noncomputable section
namespace Zolotarev.Central
open MeasureTheory Set Real BerryEsseen Match Phase Frequency Bridge Seven.Comparison

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ} {u : ℝ}

def weight (μ : Measure ℝ) := length μ/(2*π*ρ μ)

lemma weight_pos (hm : Standard μ) : 0 < weight μ :=
  div_pos (length_pos hm) (mul_pos (by positivity) (zero_lt_one.trans_le (rho_ge_one hm)))

lemma weight_le (hm : Standard μ) : weight μ ≤ 1 := by
  have hr := zero_lt_one.trans_le (rho_ge_one hm)
  rw [weight,div_le_iff₀ (by positivity)]
  nlinarith [(length_bounds hm).2,pi_gt_d2]

lemma ratio_pos (hm : Standard μ) (hn : 0 < n) : 0 < ratio μ n :=
  div_pos (zero_lt_one.trans_le (rho_ge_one hm)) (by positivity)

lemma step_ratio (hm : Standard μ) (n : ℕ) : step μ n = weight μ * ratio μ n := by
  have hr := zero_lt_one.trans_le (rho_ge_one hm)
  unfold step ratio weight
  field_simp

lemma step_le (hm : Standard μ) (hn : 0 < n) : step μ n ≤ ratio μ n := by
  rw [step_ratio hm]
  exact mul_le_of_le_one_left (ratio_pos hm hn).le (weight_le hm)

lemma scale_frequency (hm : Standard μ) (n : ℕ) (u : ℝ) :
    2*π/length μ * (step μ n*u) = u/√n := by
  have hd := length_pos hm
  unfold step
  field_simp

omit [IsProbabilityMeasure μ] in
lemma low_mem (hs : step μ n*u ∈ half) : u/√n*length μ ≤ π := by
  have h : u/√n*length μ = 2*π*(step μ n*u) := by unfold step;field_simp
  rw [h]
  nlinarith [hs.2,pi_pos]

lemma signal_eq (hm : Standard μ) (hn : 0 < n) (x u : ℝ) :
    signal μ n x (step μ n*u) =
      (prawitzKernelK2 (step μ n*u)*turn (u*x)*sumWave μ n u).re := by
  have hh : -Complex.I * (((2*π/length μ:ℝ):ℂ)) * ((step μ n*u:ℝ):ℂ) *
      ((x*√n:ℝ):ℂ) = ((-(u*x):ℝ):ℂ)*Complex.I := by
    have hc : (2*π/length μ)*(step μ n*u)*(x*√n) = u*x := by
      rw [scale_frequency hm]
      field_simp
    rw [← hc]
    push_cast
    ring
  rw [signal,Fourier.amplitude,Fourier.K,hh,scale_frequency hm]
  rfl

lemma sum_norm (hm : Standard μ) (hn : 0 < n) (hu : 0 < u) (hs : step μ n*u ∈ half) :
    ‖sumWave μ n u‖ ≤ wide u := by
  have hq : (n:ℝ)*(u/√n)^2 = u^2 := by rw [div_pow,sq_sqrt (by positivity)];field_simp
  rw [sumWave,norm_pow]
  exact disk_pow hq (by omega) (decay_low hm (by positivity) (low_mem hs))

lemma reflected_signal (hm : Standard μ) (hn : 0 < n) (x : ℝ)
    (hu : 0 < u) (hs : step μ n*u ∈ half) :
    signal μ n x (1-step μ n*u) ≤ 2*(step μ n*u)*wide u := by
  have hq : (n:ℝ)*(u/√n)^2 = u^2 := by rw [div_pow,sq_sqrt (by positivity)];field_simp
  have hi := decay_high hm (by positivity) (low_mem hs)
  unfold signal Fourier.amplitude
  apply (Complex.re_le_norm _).trans
  rw [norm_mul,norm_K,norm_pow,mul_sub,mul_one,scale_frequency hm]
  exact mul_le_mul (norm_reflected hs) (disk_pow hq (by omega) hi) (by positivity)
    (by have := hs.1; positivity)

end Zolotarev.Central
