module

public import Proof.SevenIntegrated
public import Proof.ExtractedPrawitz
public import Proof.Zolotarev.LargeMoment

@[expose] public section

/-!
Large third moment case for any positive sample size. Only a fixed split and a
single cutoff depending on the third moment are used. The four-term
estimate applies to the actual closed CDF, including at atoms.
-/

noncomputable section
namespace Zolotarev.Seven.Smoothing

open MeasureTheory Match Phase Frequency Set Real Bridge BerryEsseen

def τ : ℝ := 3/8
def scale (b : ℝ) : ℝ := 6/(b+4/5)
def modCap (b s : ℝ) : ℝ := √(1-largeProfile (6*s)/(b+4/5)^2)
def gaussian (b s : ℝ) : ℝ := exp (-(scale b*s)^2/2)
def cost (n : ℕ) (b s : ℝ) : ℝ :=
  (b*(scale b*s)^3/6+(scale b*s)^4/8) *
    ∑ j ∈ Finset.range n, modCap b s ^ j * gaussian b s ^ (n-1-j)
def lo (n : ℕ) (b s : ℝ) : ℝ :=
  ‖prawitzKernelK2 s‖ * cost n b s +
    ‖prawitzKernelK2 s - Complex.I / ((π*s : ℝ):ℂ)‖ * gaussian b s ^ n
def hi (n : ℕ) (b s : ℝ) : ℝ := ‖prawitzKernelK2 s‖ * modCap b s ^ n
def endCost (n : ℕ) (b : ℝ) : ℝ :=
  let a := n*(scale b)^2*τ^2/2
  exp (-a) * (1/a - 1/(a+1)^2) / (2*π)

def Quadrature (n : ℕ) (c b : ℝ) : Prop :=
  ∀ L H : ℝ → ℝ, IntegrableOn L (Ioc 0 τ) → IntegrableOn H (Ioc τ 1) →
    (∀ s ∈ Ioo 0 τ, L s ≤ lo n b s) → (∀ s ∈ Ioo τ 1, H s ≤ hi n b s) →
    √n*((∫ s in Ioc 0 τ, L s) + (∫ s in Ioc τ 1, H s) + endCost n b) ≤ c*b

lemma split_mem : τ ∈ Ioc (0:ℝ) 1 := by norm_num [τ,mem_Ioc]
lemma scale_pos {b : ℝ} (hb : 2 ≤ b) : 0 < scale b :=
  div_pos (by norm_num) (by linarith)

variable {P : ProbabilityMeasure ℝ} {H s : ℝ}

lemma mod_bound (hP : StandardizedLaw P) (hb : 2 ≤ ρ P) (hs : s ∈ Ioc (0:ℝ) 1) :
    ‖marginalCharFun P (scale (ρ P)*s)‖ ≤ modCap (ρ P) s := by
  have he : scale (ρ P) * s * largeD P = 6*s := by
    unfold scale largeD
    have hh : 0 < ρ P+4/5 := by linarith
    field_simp
  have hu := large_modulus (standard_iff.mp hP) hb (mul_pos (scale_pos hb) hs.1)
    (by rw [he]; linarith [hs.2,Real.pi_gt_d2])
  rw [he] at hu
  exact Real.le_sqrt_of_sq_le hu

variable {n : ℕ} {c : ℝ}

lemma diff_bound (hP : StandardizedLaw P) (hb : 2 ≤ ρ P) (hs : s ∈ Ioc (0:ℝ) 1) :
    ‖marginalCharFun P (scale (ρ P)*s)^n -
      (exp (-(n:ℝ) * scale (ρ P)^2 * s^2 / 2) : ℂ)‖ ≤ cost n (ρ P) s := by
  have ht := mul_pos (scale_pos hb) hs.1
  have hh := hP.norm_marginalCharFun_sub_exp_le_cubic_quartic
    (show thirdAbsoluteMoment P ≤ ρ P from le_rfl) (scale (ρ P)*s)
  rw [abs_of_pos ht] at hh
  have hd := (norm_marginalCharFun_pow_sub_exp_le_min P n _ (mod_bound hP hb hs) hh).trans
    (min_le_left _ _)
  rw [mul_pow,← mul_assoc] at hd
  simpa only [cost,gaussian,mul_pow] using hd

lemma normal_pow (b s : ℝ) :
    exp (-(n:ℝ) * scale b^2 * s^2 / 2) = gaussian b s ^ n := by
  unfold gaussian
  rw [← Real.exp_nat_mul]
  congr 1
  ring

lemma four_le (hn : 0 < n) (hP : StandardizedLaw P) (hb : 2 ≤ ρ P) (hq : Quadrature n c (ρ P)) :
    √n * prawitzFourTermBound P n (scale (ρ P)) τ ≤ c * ρ P := by
  have h₁ := hP.integrableOn_prawitzTerm1 n (scale_pos hb) split_mem
  have h₂ := integrableOn_prawitzTerm2 P n (scale (ρ P)) split_mem
  have h₃ := integrableOn_prawitzTerm3 n (scale (ρ P)) split_mem
  have hh := hq _ _ (h₁.add h₃) h₂ (by
    intro x hx
    have hx' : x ∈ Ioc (0:ℝ) 1 := ⟨hx.1,hx.2.le.trans split_mem.2⟩
    simp only [Pi.add_apply,lo]
    apply add_le_add (mul_le_mul_of_nonneg_left (diff_bound (n := n) hP hb hx') (norm_nonneg _))
    exact le_of_eq (congrArg _ (normal_pow (n := n) _ _))) (by
    intro x hx
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (mod_bound hP hb ⟨split_mem.1.trans hx.1,hx.2.le⟩) n) (norm_nonneg _))
  apply le_trans _ hh
  have ha : 0 < n*scale (ρ P)^2*τ^2/2 := by
    have ha := split_mem.1
    have hs := scale_pos hb
    positivity
  unfold prawitzFourTermBound endCost
  simp only [Pi.add_apply]
  rw [show (∫ x in Ioc 0 τ, _ + _) = _ from integral_add h₁ h₃]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he := div_le_div_of_nonneg_right (expIntegralE1_le_sharpened ha)
    (show 0 ≤ 2*π by positivity)
  linarith only [he]


/-- Reusable exclusion step, with the normalization supplied by a
one-jump lower bound. -/
theorem excludeAt {top : ℝ} (hn : 0 < n) (hc : 0 < c)
    (ht : √n ≤ c * top)
    (quad : ∀ b ∈ Icc (2.13:ℝ) top, Quadrature n c b)
    (hP : StandardizedLaw P)
    (ha : c*ρ P < √n * (closedCDF (normalizedSumLaw P n) (H/√n)-gaussianCDF (H/√n))) :
    ρ P ≤ 2.13 := by
  by_contra! h
  have hb : 2 ≤ ρ P := by linarith
  have hr : ρ P < top := by
    have hg : 0 ≤ gaussianCDF (H/√n) := measureReal_nonneg
    have hx : closedCDF (normalizedSumLaw P n) (H/√n) ≤ 1 := by
      unfold closedCDF
      exact (measureReal_mono (subset_univ _)).trans (by simp)
    apply lt_of_mul_lt_mul_left _ hc.le
    exact ha.trans_le ((mul_le_mul_of_nonneg_left ((sub_le_self _ hg).trans hx)
      (Real.sqrt_nonneg _)).trans (by simpa using ht))
  have hu := four_le hn hP hb (quad _ ⟨h.le,hr.le⟩)
  have he := closedCDF_sub_gaussianCDF_le_prawitzFourTermBound_of_beurling
    closedCDF_le_beurling_limit hP hn (scale_pos hb) split_mem (H/√n)
  exact (not_lt.mpr ((mul_le_mul_of_nonneg_left he (by positivity)).trans hu)) ha

lemma norm_above (ha : Above P H) :
    lowConstant*ρ P < √7 * (closedCDF (normalizedSumLaw P 7) (H/√7)-gaussianCDF (H/√7)) := by
  have he := closedCDF_normalizedSumLaw_raw P 7 (by decide) H
  rw [Nat.cast_ofNat] at he
  rw [he]
  exact ha

theorem exclude (quad : ∀ b ∈ Icc (2.13:ℝ) 6.6, Quadrature 7 lowConstant b)
    (hP : StandardizedLaw P) (ha : Above P H) : ρ P ≤ 2.13 := by
  refine excludeAt (by decide : 0 < 7) (by norm_num [lowConstant]) ?_ quad hP (H := H) ?_
  · norm_num [lowConstant]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  · simpa only [Nat.cast_ofNat] using norm_above ha

end Zolotarev.Seven.Smoothing
