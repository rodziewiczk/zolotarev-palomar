module

public import Proof.Zolotarev.FixedRow

@[expose] public section

/-!
A single set of rates for a neighborhood independent of n. Both the
radius and the square roots of the variance bounds may grow as √n.
The ordering of the two variances has no effect on any numerical rate.
-/

noncomputable section
namespace Zolotarev.Cut.LocalRow.Central

open Set Real

def rates : Rates := ⟨0.95,0.78,0.18,0.01,0.18,0.001,0.001,0.41,0.653⟩

def row (w : ℝ) (b : Bool) : LocalRow :=
  ⟨rates,0.44,0.025,0.127,0.125*w,0.016*w^2,0.016*w^2,0.14*w,0.18*w,b,a⟩

lemma admissible : rates.Admissible := by
  constructor
  · constructor <;> norm_num [rates,mem_Icc]
  all_goals norm_num [rates,mem_Icc]

lemma left_margin : 0.1 < rates.q₀ 0.41 a := by
  norm_num [rates,Rates.q₀,a]

lemma right_margin : 0.1 < rates.q₁ 0.44 0.127 := by
  norm_num [rates,Rates.q₁,Rates.qp,Rates.qm,stairPrice,clipped,min_def]

variable {n : ℕ} {w : ℝ}

lemma cap_bound (hw : 10 ≤ w) (b : Bool) :
    (row w b).cap (0.49*w) ≤ 0.06*w^2 := by
  have hw' : 0 < w := by linarith
  have hh : (7/200)/(0.49*w)^2 ≤ 0.01 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  unfold cap
  simp only [row,a]
  nlinarith

set_option maxHeartbeats 800000 in
theorem safe (hn : 100 ≤ n) (hw : 10 ≤ w) (he : w^2 = (n:ℝ)) (b : Bool) :
    (row w b).Safe n (0.49*w) := by
  have ht : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hv : 0 < w := by linarith
  have hs : 10*w ≤ (n:ℝ) := by nlinarith
  have h₀ : (0.14*w+0.18*w)/(n*(1-0.44)) ≤ 0.08 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h₁ : (0.14*w+0.18*w)/(n*0.41) ≤ 0.08 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hl : 0.016*w^2/n/(5*(0.49*w)) ≤ 0.001 := by
    rw [he,mul_div_cancel_right₀ _ hp.ne',div_le_iff₀ (by positivity)]
    linarith
  have hg : 3*((0.125*w)^2+0.016*w^2)/(2*(0.49*w)^2) ≤ 0.6 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨admissible,by omega,by positivity,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_,?_,hl,hl,le_rfl,lt_trans (by norm_num) left_margin,
    lt_trans (by norm_num) right_margin,?_,?_⟩
  · simp only [row,rates]; nlinarith
  · norm_num [row,rates]
  · norm_num [row]
  · norm_num [row,rates]
  · norm_num [row,rates,a]
  · norm_num [row,a,rates]
  · norm_num [row,mem_Ioo]
  · constructor <;> simp only [row] <;> linarith
  · exact mul_nonneg (by norm_num) hv.le
  · exact mul_nonneg (by norm_num) hv.le
  · simp only [row]; nlinarith
  · simp only [row]; nlinarith
  · simp only [row]; linarith only [hg]
  · norm_num [row,rates]
  · norm_num [row,rates]
  · norm_num [row,rates,fee]
  · simp only [row,rates]; linarith only [h₀]
  · simp only [row,rates]; linarith only [h₁]
  · simp only [row,rates]; linarith only [h₁]
  · intro _
    refine lt_trans ?_ left_margin
    rw [div_lt_iff₀ (by simp only [row]; positivity)]
    simp only [show (row w b).u = 0.44 from rfl]
    linarith only [cap_bound hw b,he,ht]
  · intro _
    refine lt_trans ?_ right_margin
    change 1/(8*(n:ℝ)*0.41) < 0.1
    rw [div_lt_iff₀ (by positivity)]
    linarith

end Zolotarev.Cut.LocalRow.Central
