module

public import Proof.SevenNormalSandwich

@[expose] public section

/-!
A single binomial jump at five summands. The odds are 5 times
a rational square, so the binomial standard deviation is rational.
-/

noncomputable section
namespace Zolotarev.Bridge

open Set Real BerryEsseen Seven.Direct

lemma cdf_at_negative {x b : ℝ} (hx : 0 ≤ x)
    (hb : b*(250663/100000) ≤ cdfPartial 13 x) :
    gaussianCDF (-x) ≤ 1/2-b := by
  rw [gaussianCDF_neg]
  have ht := cdf_mono hx
  rw [cdf_half] at ht
  linarith only [hb,(normal_sandwich hx).1,
    mul_le_mul_of_nonneg_right normalScale_window.2 (sub_nonneg.mpr ht)]

lemma five_jump_gaussian :
    gaussianCDF (-(269/1190)) ≤ 1/2 - 0.08941883 := by
  apply cdf_at_negative (by norm_num)
  norm_num [cdfPartial,cdfTerm,Finset.sum_range_succ,Nat.factorial]

theorem five_lower : (40098:ℝ)/100000 < CQ 5 := by
  let p : ℝ := 1445/3209
  have hp : p ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num [p]
  have hs : √((5:ℝ)*(p*(1-p))) = 3570/3209 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num [p]) (by norm_num)).mpr
    norm_num [p]
  have ht : bernoulliSumAtom p 5 2 = -(269/1190) := by
    unfold bernoulliSumAtom
    rw [Nat.cast_ofNat,Nat.cast_ofNat,hs]
    norm_num [p]
  have he := binary_scaled hp 5 (bernoulliSumAtom p 5 2)
  rw [closedCDF_standardizedBernoulli_sum p hp 5 (by decide) 2 (by decide),ht,
    Nat.cast_ofNat,hs] at he
  norm_num [Finset.sum_range_succ,bernoulliSumMass,p,Nat.choose] at he
  linarith only [he,five_jump_gaussian]

theorem five_scale : 99/100 ≤ normalScale * CQ 5 := by
  have he := mul_le_mul normalScale_window.1 five_lower.le (by norm_num) normalScale_pos.le
  linarith only [he]

end Zolotarev.Bridge
