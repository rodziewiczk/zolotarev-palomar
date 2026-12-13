module

public import Proof.SevenReplace

@[expose] public section

/-!
The derivative of the pole-cancelled Prawitz factor has a regular
formula in terms of the cotangent surplus.
-/

noncomputable section
namespace Zolotarev.Seven.Comparison

open MeasureTheory Match Phase Frequency Set Real BerryEsseen

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {D H t lam s : ℝ}

def cotGap (s : ℝ) := 1/(π*s)-Real.cos (π*s)/Real.sin (π*s)

def slopeIm (s : ℝ) := cotGap s - π*s*(1-s)*(1+cotGap s^2)

def slopeK (s : ℝ) : ℂ := ((1-2*s : ℝ):ℂ) + Complex.I*(slopeIm s:ℂ)

def weighted (s : ℝ) : ℂ := (s:ℂ)*prawitzKernelK2 s

lemma weighted_eq (s : ℝ) :
    weighted s = ((s*(1-s):ℝ):ℂ) + Complex.I*((s*prawitzCotReal s : ℝ):ℂ) := by
  unfold weighted prawitzKernelK2 prawitzKernelK
  push_cast
  ring

lemma deriv_im (hs : s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => x*prawitzCotReal x) (slopeIm s) s := by
  have hp := hs.1
  have ht := Real.sin_pos_of_pos_of_lt_pi (show 0 < π*s by positivity)
    (by nlinarith [hs.2,pi_pos])
  have hd : HasDerivAt (fun u : ℝ => π*u) π s := by
    simpa using (hasDerivAt_id' s).const_mul π
  have hc : HasDerivAt prawitzCotReal
      (-(Real.cos (π*s)/Real.sin (π*s)) -
        (1-s)*π/(Real.sin (π*s))^2) s := by
    unfold prawitzCotReal
    convert (((hasDerivAt_id' s).const_sub 1).mul
      (hd.cos.div hd.sin ht.ne')).add_const (1/π) using 1
    dsimp
    field_simp
    nlinarith only [congrArg (fun z : ℝ => (1-s)*π*z) (Real.sin_sq_add_cos_sq (π*s))]
  have hh := (hasDerivAt_id' s).mul hc
  change HasDerivAt (fun x => x*prawitzCotReal x) _ _ at hh
  convert hh using 1
  unfold slopeIm cotGap prawitzCotReal
  field_simp
  ring_nf
  all_goals
    nlinarith only [congrArg (fun z : ℝ => π^2*s^2*(1-s)*z) (Real.sin_sq_add_cos_sq (π*s))]

lemma weighted_deriv (hs : s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt weighted (slopeK s) s := by
  have ha : HasDerivAt (fun x : ℝ => x*(1-x)) (1-2*s) s := by
    convert (hasDerivAt_id' s).mul ((hasDerivAt_id' s).const_sub 1) using 1
    ring
  have hh := ha.ofReal_comp.add ((deriv_im hs).ofReal_comp.const_mul Complex.I)
  exact hh.congr_of_eventuallyEq (Filter.Eventually.of_forall weighted_eq)

lemma gap_bound (hs : s ∈ half) : 0 ≤ cotGap s ∧ cotGap s ≤ 1 := by
  obtain ⟨hl,hu⟩ := Smoothing.cot_high (show s ∈ Ioc (0:ℝ) (5/8) from
    ⟨hs.1,by linarith [hs.2]⟩)
  refine ⟨hl,hu.trans ?_⟩
  unfold Smoothing.cubic
  linarith [pow_le_pow_left₀ hs.1.le hs.2.le 3,hs.2]

lemma slope_bound (hs : s ∈ half) : ‖slopeK s‖ ≤ 5 := by
  obtain ⟨hl,hu⟩ := gap_bound hs
  have hv : 0 ≤ π*s*(1-s)*(1+cotGap s^2) := by
    have := hs.1
    have : 0 ≤ 1-s := by linarith [hs.2]
    positivity
  have hx : π*s*(1-s)*(1+cotGap s^2) ≤ 4 := by
    have hh : π*s*(1-s) ≤ 2 := by
      nlinarith [Real.pi_lt_d2,hs.2,pi_pos,mul_nonneg pi_pos.le (sq_nonneg s)]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hu 2)
      (show 0 ≤ π*s*(1-s) from mul_nonneg (mul_nonneg pi_pos.le hs.1.le)
        (by linarith [hs.2]))]
  have hi : |slopeIm s| ≤ 4 := by unfold slopeIm; rw [abs_le]; constructor <;> linarith
  have hr : |1-2*s| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hs.1,hs.2]
  unfold slopeK
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs]
  exact (add_le_add hr hi).trans (by norm_num)

end Zolotarev.Seven.Comparison
