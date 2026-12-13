module

public import Proof.SevenNormalSeries

@[expose] public section

/-!
Two explicit one-sided bounds, valid on the entire positive half-line.
They also imply the tail estimate used for the finite search domain.
-/

noncomputable section
namespace Zolotarev.Seven.Direct

open MeasureTheory Set Real BerryEsseen Comparison Phase Match Filter Bridge
open scoped Topology
variable {s x y r t : ℝ}

lemma cdf_nonneg (x : ℝ) : 0 ≤ gaussianCDF x := by
  unfold gaussianCDF closedCDF
  exact measureReal_nonneg

lemma cdf_half : gaussianCDF 0 = 1/2 := by
  have hh := gaussianCDF_neg 0
  rw [neg_zero] at hh
  linarith

lemma cdf_mono : Monotone gaussianCDF := by
  have hh := monotone_of_deriv_nonneg (fun x => (normal_bell x).differentiableAt)
    (fun x => by rw [(normal_bell x).deriv]; exact (exp_pos _).le)
  exact fun _ _ h => le_of_mul_le_mul_left (hh h) normalScale_pos

lemma gaussian_series {n : ℕ} {a : ℝ}
    (h : ∀ u : ℝ, 0 ≤ u → 0 ≤ a * (exp (-(u^2/2)) - ePartial n u))
    (hx : 0 ≤ x) :
    0 ≤ a*(normalScale*(gaussianCDF x - 1/2)-cdfPartial n x) := by
  let f (z : ℝ) := a*(normalScale*gaussianCDF z-cdfPartial n z)
  have he (z : ℝ) : HasDerivAt f (a*(exp (-(z^2/2))-ePartial n z)) z :=
    ((normal_bell z).sub (cdf_diff n z)).const_mul _
  have hm : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun z => (he z).continuousAt).continuousOn
      (fun z _ => (he z).hasDerivWithinAt) (fun z hz => h z (interior_subset hz))
  have hh := hm (le_refl (0:ℝ)) hx hx
  have h0 : cdfPartial n 0 = 0 := by simp [cdfPartial,cdfTerm]
  unfold f at hh
  rw [cdf_half,h0] at hh
  linarith only [hh]

theorem normal_sandwich (hx : 0 ≤ x) :
    cdfPartial 13 x ≤ normalScale*(gaussianCDF x-1/2) ∧
    normalScale*(gaussianCDF x-1/2) ≤ cdfPartial 14 x := by
  have h₁ := gaussian_series (n := 13) (a := 1) (fun u hu => by
    rw [one_mul]; exact sub_nonneg.mpr (exp_sandwich hu).1) hx
  have h₂ := gaussian_series (n := 14) (a := -1) (fun u hu => by
    linarith only [(exp_sandwich hu).2]) hx
  constructor <;> linarith only [h₁,h₂]

lemma upper_tail (hx : 2 ≤ x) : 0.97 ≤ gaussianCDF x := by
  have hh : (1.19:ℝ) ≤ cdfPartial 13 2 := by
    norm_num [cdfPartial,cdfTerm,Finset.sum_range_succ,Nat.factorial]
  have he := hh.trans (normal_sandwich (by norm_num : (0:ℝ) ≤ 2)).1
  have ht := cdf_mono (by norm_num : (0:ℝ) ≤ 2)
  rw [cdf_half] at ht
  apply le_trans _ (cdf_mono hx)
  linarith only [he,mul_le_mul_of_nonneg_right normalScale_window.2 (sub_nonneg.mpr ht)]

end Zolotarev.Seven.Direct
