module

public import Proof.DriftRound

@[expose] public section

/-! Uniform lower test from a single displaced jump, starting at n=48. -/
noncomputable section
namespace Zolotarev.Uniform
open Real Set Bridge Central BerryEsseen Beta
variable {n : ℕ}

theorem displaced_lower (hn : 48 ≤ n) : target n ≤ CQ n := by
  have hn' : 48 ≤ (n:ℝ) := by exact_mod_cast hn
  obtain ⟨b,k,h,hk,hp,hr⟩ := rounded hn'
  let p := b.p+0.30/n
  have hs : b.T (0.30/n) = p*(1-p) := by
    rw [Bias.T,show b.q-0.30/n = 1-p by unfold p;linarith [b.sum]]
  have ha := h.displaced hn' hk hp
  rw [hs,← mul_assoc 2] at ha
  have hm : b.main-0.141/n = shape p 0-0.041/n := by
    rw [shape_zero,Bias.main,Bias.d]
    unfold p
    linear_combination b.sum/6
  rw [hm] at ha
  have he := deficit p
  rw [show p^2+(1-p)^2 = 1-2*p*(1-p) by ring] at he
  have hu := rounding_price hn' hr
  change 2*optimum*(p-peak)^2 + 0.041/n ≤ normalScale * (0.0423/n) * (1-2*p*(1-p)) at hu
  rw [optimum_eq] at he hu
  have hv : 0 < 1-2*p*(1-p) := by nlinarith only [sq_nonneg (p-1/2)]
  apply le_of_mul_le_mul_left _ normalScale_pos
  apply le_of_mul_le_mul_right _ hv
  unfold target
  linear_combination ha + he + hu

lemma esseen_interval : esseenConstant ∈ Icc (0.40973:ℝ) 0.409733 := by
  have ht : √(10:ℝ)^2 = 10 := Real.sq_sqrt (by norm_num)
  have he : √(2*π)^2 = 2*π := Real.sq_sqrt (by positivity)
  have hu : √(10:ℝ) ∈ Icc (3.162277:ℝ) 3.162278 := by
    constructor <;> nlinarith only [sqrt_nonneg (10:ℝ),ht]
  have hs : √(2*π) ∈ Icc (2.506628:ℝ) 2.506629 := by
    constructor <;> nlinarith only [sqrt_nonneg (2*π),he,pi_gt_d6,pi_lt_d6]
  rw [esseenConstant,mem_Icc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith only [hu.1,hu.2,hs.1,hs.2]

theorem target_floor (hn : 19 ≤ n) : 0.4075 ≤ target n := by
  have hn' : 19 ≤ (n:ℝ) := by exact_mod_cast hn
  have hs : 0.0423/(n:ℝ) ≤ 0.00223 := by
    rw [div_le_iff₀ (by linarith)]
    linarith only [hn']
  unfold target
  linarith only [hs,esseen_interval.1]

end Zolotarev.Uniform
