module

public import Proof.FiveRates

@[expose] public section

/-! The retained smoothing slack controls the distance to a binomial
jump. Two choices of tangent will suffice for the whole grid. -/

noncomputable section
namespace Zolotarev.Five

open MeasureTheory Match Phase Frequency Set Real

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {H U N t α : ℝ}

def PhaseBound (α U N t : ℝ) :=
  α*N + 0.082*(max (2*|sin (π*t)|-5.76*N) 0)^2 ≤ U

lemma PhaseBound.tangent (h : PhaseBound α U N t) {w : ℝ} (hw : 0 ≤ w) :
    (α-5.76*w)*N+w*(2*|sin (π*t)|)-w^2/(4*0.082) ≤ U := by
  let z := max (2*|sin (π*t)|-5.76*N) 0
  have he := mul_le_mul_of_nonneg_left (show 2*|sin (π*t)|-5.76*N ≤ z from
    le_max_left _ _) hw
  change α*N + 0.082*z^2 ≤ U at h
  linear_combination h + he + (1/(4*0.082))*sq_nonneg (2*0.082*z-w)

lemma PhaseBound.small (h : PhaseBound 0.125 U N t) (hu : U < 0.0212) :
    2*|sin (π*t)| < 1.044 := by
  linarith only [h.tangent (w := 0.125/5.76) (by norm_num),hu]

lemma near_phase (h : 2*|sin (π*t)| < 1.044) :
    ∃ j : ℤ, 5.94*|(j:ℝ)-t| ≤ 2*|sin (π*t)| := by
  obtain ⟨j,hj⟩ := Seven.near_phase (t := t) (by linarith)
  let d := |(j:ℝ)-t|
  have hd : 0 ≤ d := abs_nonneg _
  have hu : d ≤ 0.182 := by unfold d; linarith
  have hz : π*d ≤ π/2 := by linarith [pi_pos,mul_le_mul_of_nonneg_left hu pi_pos.le]
  have hw : |sin (π*d)| = |sin (π*t)| := by
    rw [show π*d = |(j:ℝ)*π-π*t| by rw [show (j:ℝ)*π-π*t=π*((j:ℝ)-t) by ring,abs_mul,abs_of_pos pi_pos]]
    have aux (z : ℝ) : |sin (|z|)| = |sin z| := by
      rcases le_total 0 z with hh|hh
      · rw [abs_of_nonneg hh]
      · rw [abs_of_nonpos hh,sin_neg,abs_neg]
    rw [aux,Real.sin_int_mul_pi_sub]
    simp [abs_mul,abs_zpow]
  refine ⟨j,?_⟩
  have hs := sin_le_sin_of_le_of_le_pi_div_two (x := 3.1415*d)
    (by linarith [pi_pos]) hz (mul_le_mul_of_nonneg_right pi_gt_d4.le hd)
  have he := (Frequency.sin_lower (3.1415*d) (by positivity)).trans (hs.trans (le_abs_self _))
  rw [hw] at he
  change 5.94*d ≤ _
  have ht := pow_le_pow_left₀ hd hu 2
  linarith only [hd,he,mul_le_mul_of_nonneg_left ht hd]

lemma b_upper : bUpper 5 ≤ 5.76 := by
  have he : √(Mmax 5) ≤ 1.262 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num [Mmax]⟩
  have hh := pow_le_pow_left₀ pi_pos.le pi_lt_d4.le 3
  have hk := mul_le_mul pi_lt_d4.le he (sqrt_nonneg _) (by norm_num)
  rw [bUpper,Nat.cast_ofNat]
  linarith only [hh,hk]

variable (hm : Standard μ)
include hm

lemma c_lower (hz : H*r μ ∈ Icc (-0.52:ℝ) 0) : 0.082 ≤ cFee μ 5 H := by
  have hr := hm.r_pos
  have hv : r μ ^ 2 ≤ 1/4 := by nlinarith [radius_le hm]
  have hi : 0 < M μ 5 H := by unfold M; positivity
  have hb := budget_pos (z := H*r μ) hi
    (show (H*r μ)^2 ≤ M μ 5 H from le_add_of_nonneg_left (by positivity))
  have hu : M μ 5 H ≤ 1.5204 := by
    rw [M,Nat.cast_ofNat]
    nlinarith [hz.1,hz.2]
  have hs : √(M μ 5 H) ≤ 1.234 := sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have ht : (H*r μ)^2 + (H*r μ)/4 ≤ 0.52^2-0.52/4 := by nlinarith [hz.1,hz.2]
  have hk : budget (M μ 5 H) (H*r μ) ≤ 1.699 := by
    unfold budget
    generalize √(M μ 5 H) = z at hs ⊢
    rw [M,Nat.cast_ofNat]
    linarith
  have hπ := pow_le_pow_left₀ pi_pos.le pi_lt_d4.le 2
  have ht' := mul_le_mul hπ hk hb.le (sq_nonneg _)
  have hn : (2.236:ℝ) ≤ √5 := le_sqrt (by norm_num) (by norm_num) |>.mpr (by norm_num)
  rw [cFee,Nat.cast_ofNat,le_div_iff₀ (by positivity)]
  linarith only [ht',hn]

theorem to_phase (hz : H*r μ ∈ Icc (-0.52:ℝ) 0)
    (hu : α*(5*excess μ)+slack μ H 0.74 ≤ U) :
    PhaseBound α U (5*excess μ) (5*p μ+H*r μ) := by
  have hb := (fee_bounds hm (by decide : 0 < 5) (H := H)
    ⟨by linarith [hz.1],by linarith [hz.2]⟩).1.trans b_upper
  have hf := phase_price hm (by decide : 0 < 5) H (by norm_num : (0:ℝ) ≤ 0.74)
  simp only [Nat.cast_ofNat, mul_assoc (bFee μ 5 H 0.74)] at hf
  have hn := mul_nonneg (by norm_num : (0:ℝ) ≤ 5) hm.excess_nonneg
  rw [PhaseBound]
  refine le_trans (add_le_add le_rfl (le_trans ?_ hf)) hu
  exact mul_le_mul (c_lower hm hz) (pow_le_pow_left₀ (le_max_right _ _)
    (max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_right hb hn) _) le_rfl) _)
    (sq_nonneg _) ((by norm_num : (0:ℝ) ≤ 0.082).trans (c_lower hm hz))

end Zolotarev.Five
