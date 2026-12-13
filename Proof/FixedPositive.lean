module

public import Proof.FixedRecovery
public import Proof.SevenEndpoint

@[expose] public section

/-! Positive moment excess forces a nonzero within-group variance. -/

noncomputable section
namespace Zolotarev.SplitAt

open MeasureTheory Set Real BerryEsseen BerryEsseen.Mixture Match Cut

open Bridge

lemma degenerate_noise {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : Noise μ) (he : second μ = 0) : μ = Measure.dirac 0 := by
  have ha := (integral_eq_zero_iff_of_nonneg (fun x : ℝ => sq_nonneg x) h.int_sq).mp he
  have hm : (id : ℝ → ℝ) =ᵐ[μ] (fun _ => 0) := ha.mono fun x hx => by
    change x^2 = 0 at hx
    exact sq_eq_zero_iff.mp hx
  simpa only [Measure.map_id,Measure.map_const,measure_univ,one_smul] using Measure.map_congr hm

lemma no_noise {P : ProbabilityMeasure ℝ} {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (h : Rescaled P (Measure.dirac 0) (Measure.dirac 0) t (t*(1-t))) :
    P = standardizedBernoulli t ht := by
  apply Subtype.ext
  change (P : Measure ℝ) = (standardizedBernoulli t ht : Measure ℝ)
  rw [standardizedBernoulli_coe,show (P : Measure ℝ) = _ from h,mixture,shiftOneLaw,
    Measure.map_dirac,add_zero,Measure.map_add _ _ (by fun_prop),
    Measure.map_smul _ (by fun_prop),Measure.map_smul _ (by fun_prop),
    Measure.map_dirac,Measure.map_dirac,zero_sub]
  rfl

lemma bernoulli_excess {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    excess (standardizedBernoulli t ht) = 0 := by
  have hs := standard_iff.mp (standardizedBernoulli_standardized t ht)
  have hv := mul_pos ht.1 (sub_pos.mpr ht.2)
  have hr := sqrt_pos_of_pos hv
  have hp : p (standardizedBernoulli t ht) = t := by
    rw [p,integral_standardizedBernoulli]
    simp only [down,← neg_div,neg_neg,max_eq_left (div_nonneg ht.1.le hr.le),
      max_eq_right (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr ht.2.le)) hr.le),
      div_pow,sq_sqrt hv.le]
    have hn := ht.1.ne'
    have hq := (sub_pos.mpr ht.2).ne'
    field_simp
    ring
  have hq : q (standardizedBernoulli t ht) = 1-t := by linarith [hs.p_add_q]
  rw [excess,show ρ (standardizedBernoulli t ht) = rhoB t from
    thirdAbsoluteMoment_standardizedBernoulli t ht, B, r, hp, hq,rhoB]
  ring

namespace Valid

variable {z : ℝ} {P : ProbabilityMeasure ℝ} (h : Valid z P)
include h

theorem variance_pos (he : 0 < excess P) :
    0 < variance (left z P) (right z P) (prob z P) := by
  have hl : 0 ≤ second (left z P) := integral_nonneg fun _ => sq_nonneg _
  have hr : 0 ≤ second (right z P) := integral_nonneg fun _ => sq_nonneg _
  by_contra! hf
  unfold variance at hf
  have h₀ : second (left z P) = 0 := by
    by_contra hne
    linarith only [hf,mul_pos h.neg (lt_of_le_of_ne hl (Ne.symm hne)),mul_nonneg h.pos.le hr]
  have h₁ : second (right z P) = 0 := by
    by_contra hne
    linarith only [hf,mul_pos h.pos (lt_of_le_of_ne hr (Ne.symm hne)),mul_nonneg h.neg.le hl]
  have ha := h.rescaled
  have hw : width z P = prob z P*(1-prob z P) := by rw [h.total,variance,h₀,h₁]; ring
  rw [hw,left,right,degenerate_noise (h.noise_law h.left_ne) h₀,
    degenerate_noise (h.noise_law h.right_ne) h₁] at ha
  have hp : prob z P ∈ Ioo (0:ℝ) 1 := ⟨h.pos,by linarith [h.neg]⟩
  exact he.ne ((congrArg (fun Q : ProbabilityMeasure ℝ => excess Q)
    (no_noise hp ha)).trans (bernoulli_excess hp)).symm

end Valid
end Zolotarev.SplitAt
