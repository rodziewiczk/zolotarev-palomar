module

public import Proof.OneCentral
public import Proof.OneTangent

@[expose] public section

/-! A direct proof for one observation. The middle range picks
the two contact points by matching the CDF at the given threshold. -/
noncomputable section
namespace Zolotarev.One
open MeasureTheory Set Real BerryEsseen Bridge Match

variable {P : ProbabilityMeasure ℝ} {x F : ℝ}

lemma simple (hP : StandardizedLaw P) : 0.36 ≤ CQ 1 * ρ P :=
  le_trans (by norm_num : (0.36:ℝ) ≤ 0.36*1)
    (mul_le_mul cq_floor hP.thirdAbsoluteMoment_ge_one (by norm_num) (by linarith [cq_floor]))

lemma below_half (hP : StandardizedLaw P) (hF : closedCDF P x ≤ 0.5) :
    closedCDF P x - gaussianCDF x ≤ CQ 1 * ρ P := by
  have hh := test (by norm_num : (0:ℝ) < 1)
  norm_num [mass,moment] at hh
  have hr : 1 ≤ ρ P := hP.thirdAbsoluteMoment_ge_one
  have hc : CQ 1 ≤ CQ 1 * ρ P :=
    le_mul_of_one_le_right (by linarith [cq_floor]) hr
  rcases le_total (-1) x with h|h
  · have hm : gaussianCDF (-1) ≤ gaussianCDF x := measureReal_mono (Iic_subset_Iic.mpr h)
    linarith
  have he := cantelli hP (by linarith : x ≤ 0)
  rcases le_total x (-1.4) with hx|hx
  · have hu : closedCDF P x ≤ 0.36 := by
      apply le_of_mul_le_mul_right _ (show 0 < 1+x^2 by positivity)
      nlinarith
    linarith [simple hP,show 0 ≤ gaussianCDF x from measureReal_nonneg]
  have hb : 0.4*x^2+0.5*x-0.1 ≤ 0 := by nlinarith
  have hs : closedCDF P x ≤ 0.5+0.4*(1+x) := by
    apply le_of_mul_le_mul_right _ (show 0 < 1+x^2 by positivity)
    linarith only [he,mul_nonneg_of_nonpos_of_nonpos (show x+1 ≤ 0 by linarith) hb]
  linarith [slope h]

lemma above_contact (hP : StandardizedLaw P) (hx : x ≤ -0.6)
    (hF : mass (2/3) ≤ closedCDF P x) : closedCDF P x - gaussianCDF x ≤ CQ 1 * ρ P := by
  have hh := tangent hP hx (a := 2/3) le_rfl (by norm_num)
  have he := cantelli hP (by linarith : x ≤ 0)
  have ht : -(2/3:ℝ) ≤ x := by
    have hu := (mul_le_mul_of_nonneg_right hF (by positivity : 0 ≤ 1+x^2)).trans he
    norm_num [mass] at hu
    nlinarith
  have hg : gaussianCDF (-(2/3)) ≤ gaussianCDF x := measureReal_mono (Iic_subset_Iic.mpr ht)
  have hf : 1 ≤ CQ 1 * fee (2/3) := by
    norm_num [fee,rightValue,leftValue,bend]
    linarith [cq_floor]
  linarith only [hg,test (by norm_num : (0:ℝ)<2/3),
    mul_le_mul_of_nonneg_left hh (show 0 ≤ CQ 1 by linarith [cq_floor]),
    mul_le_mul_of_nonneg_right hf (sub_nonneg.mpr hF)]

lemma contact_exists (hF : 0.5 ≤ F) (hu : F ≤ mass (2/3)) (hx : F*(1+x^2) ≤ 1) :
    ∃ a : ℝ, 2/3 ≤ a ∧ a ≤ 1 ∧ F = mass a ∧ -a ≤ x := by
  have hp : 0 < F := by linarith
  have he : x^2 ≤ 1/F-1 := by rw [le_sub_iff_add_le,le_div_iff₀ hp];linarith
  have hl : (2/3:ℝ)^2 ≤ 1/F-1 := by
    rw [le_sub_iff_add_le,le_div_iff₀ hp]
    norm_num [mass] at hu
    linarith
  have hi : 1/F-1 ≤ 1 := by rw [sub_le_iff_le_add,div_le_iff₀ hp];linarith
  let a := √(1/F-1)
  have ha : a^2 = 1/F-1 := sq_sqrt (by linarith)
  have hz : 0 ≤ a := sqrt_nonneg _
  refine ⟨a,by nlinarith,by nlinarith,?_,by nlinarith⟩
  rw [mass,ha,show 1+(1/F-1) = 1/F by ring]
  field_simp

theorem bound (hP : StandardizedLaw P) (x : ℝ) :
    closedCDF P x - gaussianCDF x ≤ CQ 1 * ρ P := by
  rcases le_total (-0.6) x with hx|hx
  · exact (central hP hx).trans (mul_le_mul_of_nonneg_right cq_floor
      (thirdAbsoluteMoment_nonneg P))
  rcases le_total (closedCDF P x) 0.5 with hF|hF
  · exact below_half hP hF
  rcases le_total (mass (2/3)) (closedCDF P x) with h|h
  · exact above_contact hP hx h
  obtain ⟨a,ha,hu,he,hx'⟩ := contact_exists hF h (cantelli hP (by linarith : x ≤ 0))
  have hr := tangent hP hx ha hu
  rw [he,sub_self,mul_zero,add_zero] at hr
  have hm : gaussianCDF (-a) ≤ gaussianCDF x := measureReal_mono (Iic_subset_Iic.mpr hx')
  linarith only [he,hm,test (show 0 < a by linarith),
    mul_le_mul_of_nonneg_left hr (show 0 ≤ CQ 1 by linarith [cq_floor])]

theorem one : BerryEsseen.optimalConstant 1 = Zolotarev.Bridge.CQ 1 := by
  apply equality_of_no_beats (by decide)
  intro P hP x hb
  apply hb.not_ge
  rw [normalizedSumLaw_one,Nat.cast_one,sqrt_one,one_mul]
  exact bound hP x

end Zolotarev.One
