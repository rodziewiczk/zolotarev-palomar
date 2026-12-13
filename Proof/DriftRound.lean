module

public import Proof.DriftRestore
public import Proof.CentralShape

@[expose] public section

/-! A nearest jump after shifting by 3/10. -/
noncomputable section
namespace Zolotarev.Uniform
open Real Set Bridge Central BerryEsseen Beta
variable {n : ℕ}

def target (n : ℕ) := esseenConstant - 0.0423/n

lemma rounded (hn : 48 ≤ (n:ℝ)) :
    ∃ (b : Bias) (k : ℕ), b.Near ∧ k < n ∧ (n:ℝ)*b.p = k ∧
      |(n:ℝ)*(b.p+0.30/n-peak)| ≤ 1/2 := by
  have hn' : 0 < (n:ℝ) := by linarith
  have hl := peak_bounds.1
  have hu : peak ≤ 0.419 := by
    unfold peak
    have hh : √(10:ℝ)^2 = 10 := Real.sq_sqrt (by norm_num)
    nlinarith only [hh,sqrt_nonneg (10:ℝ)]
  let k := ⌊(n:ℝ)*peak+0.20⌋₊
  have hk : (k:ℝ) ≤ n*peak+0.20 :=
    Nat.floor_le (by have := peak_mem.1;positivity)
  have hj : (n:ℝ)*peak+0.20 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  let p := (k:ℝ)/n
  have hp : p ∈ Icc (0.4:ℝ) 0.425 := by
    unfold p
    rw [mem_Icc,le_div_iff₀ hn',div_le_iff₀ hn']
    constructor
    · linarith only [hn,hj,mul_lt_mul_of_pos_left hl hn']
    · linarith only [hn,hk,mul_le_mul_of_nonneg_left hu hn'.le]
  have he : (n:ℝ)*p = k := mul_div_cancel₀ _ hn'.ne'
  let b : Bias := ⟨p,1-p,by linarith [hp.1],by linarith [hp.2],by ring⟩
  refine ⟨b,k,hp,?_,he,?_⟩
  · have hh : (k:ℝ) < n := by
      rw [← he]
      nlinarith only [mul_lt_mul_of_pos_left (show p < 1 by linarith [hp.2]) hn']
    exact_mod_cast hh
  · change |(n:ℝ)*(p+0.30/n-peak)| ≤ 1/2
    rw [mul_sub,mul_add,he,mul_div_cancel₀ _ hn'.ne',abs_le]
    constructor <;> linarith only [hk,hj]

lemma rounding_price {p : ℝ} (hn : 48 ≤ (n:ℝ)) (hr : |(n:ℝ)*(p-peak)| ≤ 1/2) :
    2*optimum*(p-peak)^2 + 0.041/n ≤ normalScale * (0.0423/n) * (1-2*p*(1-p)) := by
  have hn' : 0 < (n:ℝ) := by linarith
  have ho : optimum ≤ 1.03 := by
    unfold optimum
    nlinarith only [show √(10:ℝ)^2 = 10 from Real.sq_sqrt (by norm_num),sqrt_nonneg (10:ℝ)]
  have he : 2*optimum*(p-peak)^2 ≤ 0.011/n := by
    have hl := pow_le_pow_left₀ (abs_nonneg _) hr 2
    rw [sq_abs,mul_pow] at hl
    have ha := mul_le_mul_of_nonneg_left hl (show 0 ≤ optimum by linarith [optimum_gt])
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn')
    rw [show (n:ℝ)^2*(0.011/n) = 0.011*n by field_simp]
    linarith only [ha,ho,hn]
  have ht := normalScale_window.1
  have hh : 0.5 ≤ 1-2*p*(1-p) := by nlinarith only [sq_nonneg (p-1/2)]
  have hu : 1.25 ≤ normalScale*(1-2*p*(1-p)) := by nlinarith only [ht,hh]
  rw [mul_right_comm normalScale]
  apply (add_le_add_left he _).trans
  field_simp
  linarith only [hu]

end Zolotarev.Uniform
