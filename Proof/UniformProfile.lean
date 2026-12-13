module

public import Proof.UniformVerified
public import Proof.LargeMoment

@[expose] public section

noncomputable section
namespace Zolotarev.Uniform
open MeasureTheory Set Real BerryEsseen Match Phase Frequency Seven.Comparison Seven.Tariff

variable {d n k : ℕ} {D a s t u : ℝ}

lemma sizes (_hs : s ∈ half) :
    39.4*s^2 ≤ (2*π*s)^2 ∧ (2*π*s)^2 ≤ 40*s^2 := by
  rw [mul_pow (2*π)]
  constructor <;> apply mul_le_mul_of_nonneg_right _ (sq_nonneg _) <;>
    nlinarith [pi_gt_d4,pi_lt_d4]

lemma reflect (hs : s ∈ half) (hh : 0.36 < s) : 3 ≤ aProfile s := by
  rw [aProfile,ite_eq_right (not_le.mpr hh)]
  let z := 2*π*(1-s)
  have he : 3.14 ≤ z := by unfold z; nlinarith [hs.2,pi_gt_d4,pi_pos]
  have hu : z ≤ 4.03 := by unfold z; nlinarith [pi_lt_d4,pi_pos]
  change 3 ≤ z^2*(1-z/5)
  linarith only [he,hu,mul_nonneg (mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hu))
    (show 0 ≤ z+2.17 by linarith)]

lemma global_prof (hs : s ∈ half) :
    16*s^2 ≤ cosine s ∧ 14*s^2 ≤ ray s ∧ 12*s^2 ≤ aProfile s ∧
    aProfile s ≤ 40*s^2 := by
  obtain ⟨hl,hu⟩ := cot_domain hs
  have he : 2*s ≤ sin (π*s) := by
    convert Real.mul_le_sin hl.le hu using 1
    field_simp
  have hp := hs.1
  have hx : 16*s^2 ≤ cosine s := by
    rw [cosine,mul_assoc,cos_two_mul]
    nlinarith only [Real.sin_sq_add_cos_sq (π*s),pow_le_pow_left₀ (by positivity) he 2]
  have hy : 14*s^2 ≤ ray s := by
    have hh : 0.356 ≤ 1-1.023*(2*π*s)/5 := by linarith [pi_lt_d4]
    unfold ray
    linarith only [mul_le_mul (sizes hs).1 hh (by norm_num) (sq_nonneg _),sq_nonneg s]
  refine ⟨hx,hy,?_⟩
  rcases le_or_gt s 0.36 with h|h
  · rw [aProfile,ite_eq_left h]
    unfold cosine at hx
    constructor
    · nlinarith
    · linarith only [(sizes hs).2,show 1-(2*π*s)^2/2 ≤ cos (2*π*s) from
        Real.one_sub_sq_div_two_le_cos]
  · constructor <;> nlinarith [reflect hs h,profile_lt hs,hs.2]

lemma local_prof (hs : s ∈ half) (hh : s ≤ 0.1) :
    38*s^2 ≤ cosine s ∧ 34*s^2 ≤ ray s ∧ 38*s^2 ≤ aProfile s := by
  have hp := hs.1
  have he : (2*π*s)^2 ≤ 0.4 := by nlinarith [(sizes hs).2]
  have hx : 38*s^2 ≤ cosine s := by
    unfold cosine
    linarith only [cos_le_one_sub_sq_div_two_add_pow4_div_24 (2*π*s),(sizes hs).1,
      mul_le_mul_of_nonneg_right he (sq_nonneg (2*π*s)),sq_nonneg s]
  have hy : 34*s^2 ≤ ray s := by
    have hv : 0.87 ≤ 1-1.023*(2*π*s)/5 := by nlinarith [pi_lt_d4]
    unfold ray
    linarith only [mul_le_mul (sizes hs).1 hv (by norm_num) (sq_nonneg _),sq_nonneg s]
  exact ⟨hx,hy,by rw [aProfile,ite_eq_left (by linarith)];exact hx⟩

end Zolotarev.Uniform
