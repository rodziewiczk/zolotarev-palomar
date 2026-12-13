module

public import Proof.CentralDominated

@[expose] public section

/-! A common Gaussian bound at both ends of the interval. The length
is the binary period plus the moment excess, with no moment cutoff. -/
noncomputable section
namespace Zolotarev.Central
open MeasureTheory Set Real BerryEsseen Match Phase Frequency Seven.Comparison

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {s t : ℝ}

lemma length_eq (hm : Standard μ) : length μ = ρ μ + 2*r μ := by
  rw [length,excess,binary_period hm]
  ring

lemma length_bounds (hm : Standard μ) : ρ μ ≤ length μ ∧ length μ ≤ 2*ρ μ := by
  rw [length_eq hm]
  constructor <;> linarith [hm.r_pos,radius_le hm,rho_ge_one hm]

lemma length_two (hm : Standard μ) : 2 ≤ length μ :=
  (two_period hm).trans (le_add_of_nonneg_right hm.excess_nonneg)

lemma damp {z : ℂ} (h : ‖z‖^2 ≤ 1 - t^2/8) : ‖z‖ ≤ exp (-t^2/16) := by
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [sq (exp _),← exp_add]
  linarith [add_one_le_exp (-t^2/16 + -t^2/16)]

lemma decay_line (hm : Standard μ) (ht : 0 < t) (hy : t*length μ ≤ 4) :
    ‖charFun μ t‖^2 ≤ 1 - t^2/8 := by
  have hd : period μ + excess μ ≤ 1.023*length μ := by
    change length μ ≤ _
    linarith [length_pos hm]
  apply (linear_cap hm hd ht).trans
  linarith only [mul_le_mul_of_nonneg_left
    (show 1/8 ≤ 1-1.023*(t*length μ)/5 by linarith) (sq_nonneg t)]

lemma decay_low (hm : Standard μ) (ht : 0 < t) (hy : t*length μ ≤ π) :
    ‖charFun μ t‖ ≤ exp (-t^2/16) :=
  damp (decay_line hm ht (hy.trans (by linarith [pi_lt_d2])))

lemma chord_lower {y : ℝ} (hy : y ∈ Icc (0:ℝ) π) :
    y^2/8 ≤ 2*(1-cos y) := by
  have he : y^2 ≤ 10 := by nlinarith [hy.1,hy.2,pi_lt_d4,pi_pos]
  nlinarith only [cos_le_one_sub_sq_div_two_add_pow4_div_24 y,
    mul_le_mul_of_nonneg_left he (sq_nonneg y),sq_nonneg y]

lemma decay_high (hm : Standard μ) (ht : 0 < t) (hy : t*length μ ≤ π) :
    ‖charFun μ (2*π/length μ-t)‖ ≤ exp (-t^2/16) := by
  let z := 2*π/length μ-t
  have hd := length_pos hm
  have he : z*length μ = 2*π-t*length μ := by unfold z;field_simp
  have ht' : t ≤ z := (mul_le_mul_iff_left₀ hd).mp (by linarith)
  have hz := ht.trans_le ht'
  rcases le_total (z*length μ) 4 with hl|hu
  · exact damp ((decay_line hm hz hl).trans (by nlinarith))
  let R := max (2*π/z) (max (B μ) (2*max (p μ) (q μ)/m μ))
  have hr : 2*π/z ≤ R := le_max_left _ _
  have hb : B μ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hs : 2*max (p μ) (q μ)/m μ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hp := lt_of_lt_of_le (by positivity : 0 < 2*π/z) hr
  have hh : period μ+(1-2*m μ/R)*excess μ ≤ length μ := by
    have := hm.m_pos
    unfold length
    linarith [mul_nonneg (show 0 ≤ 2*m μ/R by positivity) hm.excess_nonneg]
  have h := high hm hb hs hh hz.le ⟨hu,by linarith [mul_pos ht hd]⟩
    (by rw [mul_comm z];exact (div_le_iff₀ hz).mp hr)
  rw [he,cos_two_pi_sub] at h
  apply h.trans
  rw [sqrt_le_iff]
  refine ⟨(exp_pos _).le,?_⟩
  have hc : t^2/8 ≤ 2*(1-cos (t*length μ))/length μ^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [chord_lower ⟨(mul_pos ht hd).le,hy⟩]
  rw [sq (exp _),← exp_add]
  linarith [add_one_le_exp (-t^2/16 + -t^2/16)]

end Zolotarev.Central
