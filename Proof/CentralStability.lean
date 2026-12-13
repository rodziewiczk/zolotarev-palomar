module

public import Proof.CentralShape

@[expose] public section

/-! A fixed relative tolerance suffices, even when the third moment
is unbounded. Multiplying by the reciprocal period keeps the binary
moment between 1/2 and 1 throughout. -/
noncomputable section
namespace Zolotarev.Central
open MeasureTheory Real Set Match Frequency Cut Bridge BerryEsseen

def tol : ℝ := 1/100000000

lemma scalar_window {u d x : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hd : 0 ≤ d)
    (h : (optimum - tol) * (u^2+(1-u)^2+d) ≤ shape u x + 2/3*d) :
    u ∈ Icc (0.41865:ℝ) 0.43 ∧ d ≤ tol*4 ∧ |x| ≤ 0.04 := by
  have ha := shape_max hu.2 x
  have hq := deficit u
  have hb : u^2+(1-u)^2 ≤ 1 := by nlinarith [hu.1,hu.2]
  have hg : 2*(u-peak)^2 + d/4 + (shape u 0 - shape u x) ≤ tol := by
    unfold tol at *
    nlinarith only [h,hq,hb,hd,mul_le_mul_of_nonneg_right optimum_gt.le hd,
      mul_le_mul_of_nonneg_right optimum_gt.le (sq_nonneg (u-peak))]
  have hh : (u-peak)^2 ≤ 0.000000005 := by unfold tol at hg; linarith
  have hk : 0.4188 ≤ peak := by
    unfold peak
    have he : √(10:ℝ)^2 = 10 := Real.sq_sqrt (by norm_num)
    nlinarith [sqrt_nonneg (10:ℝ)]
  have hj : peak ≤ 0.42 := by
    unfold peak
    have he : √(10:ℝ)^2 = 10 := Real.sq_sqrt (by norm_num)
    nlinarith [sqrt_nonneg (10:ℝ)]
  have hp : u ∈ Icc (0.41865:ℝ) 0.43 := by
    have hl : -0.0001 ≤ u-peak := by nlinarith
    have hr : u-peak ≤ 0.0001 := by nlinarith
    exact ⟨by linarith, by linarith⟩
  refine ⟨hp,by linarith [sq_nonneg (u-peak)],?_⟩
  by_contra! hbad
  unfold tol at hg
  linarith [shape_drop hp.2 hbad.le,sq_nonneg (u-peak)]

variable {P : ProbabilityMeasure ℝ} {x : ℝ} {n : ℕ}

theorem stable (hP : StandardizedLaw P)
    (h : (optimum - tol) * (r P * ρ P) ≤ shape (p P) x + 2/3*(r P * excess P)) :
    Window P x := by
  have hm := standard_iff.mp hP
  have hq : q P = 1-p P := by linarith [hm.p_add_q]
  have he : r P * ρ P = p P^2+(1-p P)^2 + r P * excess P := by
    unfold excess
    rw [← hq]
    linarith [binary_identity hm]
  rw [he] at h
  obtain ⟨hp,hd,hx⟩ := scalar_window
    ⟨hm.p_pos.le,by linarith [hm.q_pos]⟩ (mul_nonneg hm.r_pos.le hm.excess_nonneg) h
  have hr : 0.4 ≤ r P := by
    have ha := hm.r_sq
    rw [hq] at ha
    nlinarith [hp.1,hp.2,hm.r_pos]
  unfold tol at hd
  exact ⟨hp,by nlinarith [mul_le_mul_of_nonneg_right hr hm.excess_nonneg],hx⟩

end Zolotarev.Central
