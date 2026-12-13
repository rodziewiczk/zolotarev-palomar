module

public import Proof.FixedPositive

@[expose] public section

/-!
Seven summands. A strict comparison on the localized window, using
the same threshold -1/4 for every input law, with no atom splitting.
-/

noncomputable section
namespace Zolotarev.SplitAt

open MeasureTheory Set Real BerryEsseen BerryEsseen.Mixture Match Cut

open Bridge

variable {z : ℝ} {P : ProbabilityMeasure ℝ} {x : ℝ}

/-- Convert a certified row and the conditional laws into the common comparison. -/
theorem Valid.realize {n : ℕ} {m : ℝ} {d : LocalRow} (h : Valid z P)
    (hv : 0 < variance (left z P) (right z P) (prob z P))
    (hd : d.Safe n m)
    (hf : d.Fits n (left z P) (right z P) (prob z P) (√(width z P)*z)
      (x*√n*√(width z P))) : HasCut P n x := by
  have hg : Groups (left z P) (right z P) (prob z P) (√(width z P)*z) (thirdAbsoluteMoment P) :=
    ⟨h.noise_law h.left_ne,h.noise_law h.right_ne,h.lower_support,h.upper_support,hv,
      by rw [← h.total]; exact h.third⟩
  refine ⟨⟨left z P,inferInstance⟩,⟨right z P,inferInstance⟩,d.s,prob z P,√(width z P)*z,
    x*√n*√(width z P),d.u,d.τ,n,d.V,d.R,d.u-d.α,m,d.S,
    hg,?_,hd.bounds hf,?_⟩
  · change Rescaled P (left z P) (right z P) (prob z P)
      (prob z P*(1-prob z P)+variance (left z P) (right z P) (prob z P))
    rw [← h.total]
    exact h.rescaled
  · change x = _ / √((↑n:ℝ)*(prob z P*(1-prob z P)+variance (left z P) (right z P) (prob z P)))
    rw [← h.total,sqrt_mul (by positivity),mul_assoc]
    have hm : 0 < √(width z P) := by rw [h.root]; exact inv_pos.mpr h.gap_pos
    have hn : 0 < n := by have := hd.size; omega
    rw [mul_div_cancel_right₀ _ (by positivity)]

end Zolotarev.SplitAt

namespace Zolotarev.Quarter
open MeasureTheory Set Real BerryEsseen BerryEsseen.Mixture Match Cut Bridge SplitAt
variable {P : ProbabilityMeasure ℝ} {x : ℝ}

lemma raw_position (hP : StandardizedLaw P) (hw : SevenWindow P x) :
    x*√7 ≤ 0 ∧ (x*√7)^2 ≤ 1.243 := by
  have hm := standard_iff.mp hP
  obtain ⟨hp,hz,_⟩ := hw
  have hr : 0.2436 ≤ r P^2 := by
    rw [hm.r_sq, show q P = 1-p P by linarith [hm.p_add_q]]
    nlinarith [mul_nonneg (sub_nonneg.mpr hp.1) (show 0 ≤ 0.58-p P by linarith [hp.2])]
  have hs : (x*√7*r P)^2 ≤ (55/100:ℝ)^2 := by nlinarith [hz.1,hz.2]
  rw [mul_pow] at hs
  exact ⟨nonpos_of_mul_nonpos_left hz.2 hm.r_pos,
    by linarith only [hs,mul_le_mul_of_nonneg_left hr (sq_nonneg (x*√7))]⟩

theorem fixed_cut (hP : StandardizedLaw P) (he : 0 < excess P) (hw : SevenWindow P x) :
    HasCut P 7 x := by
  have h : Input P :=
    ⟨hP,⟨standard_iff.mp hP,by exact ⟨by linarith [hw.1.1],by linarith [hw.1.2]⟩⟩,by linarith [hw.2.2]⟩
  have hv := h.valid.variance_pos he
  obtain ⟨hr,hr'⟩ := raw_position hP hw
  have hb : prob (1/4) P ∈ Icc (0.41:ℝ) 0.51 := by
    have he := h.near.mass_cost.1
    change 0.68*(p P-prob (1/4) P) ≤ p P*excess P at he
    exact ⟨by linarith only [he,hw.1.1,mul_le_mul_of_nonneg_left hw.2.2 h.near.toStandard.p_pos.le],
      h.bounds.2⟩
  obtain ⟨d,hd,hf⟩ := LocalRow.AtSeven.select hb h.valid.total hv h.overall_bound h.low_bound hr hr'
  apply h.valid.realize hv hd
  simpa only [Nat.cast_ofNat,div_eq_mul_inv,one_mul] using hf

theorem strict_on_window (hP : StandardizedLaw P) (he : 0 < excess P) (hw : SevenWindow P x) :
    √7*(closedCDF (normalizedSumLaw P 7) x - gaussianCDF x) < CQ 7*thirdAbsoluteMoment P := by
  simpa only [Nat.cast_ofNat] using (fixed_cut hP he hw).strict seven_scale

theorem seven_of_window
    (locate : ∀ P : ProbabilityMeasure ℝ, StandardizedLaw P → ∀ x : ℝ,
      Beats P 7 x → 0 < excess P → SevenWindow P x) :
    optimalConstant 7 = CQ 7 :=
  seven_of_localization locate fun _ h _ he hw => fixed_cut h he hw

end Zolotarev.Quarter
