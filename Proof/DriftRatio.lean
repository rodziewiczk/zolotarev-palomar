module

public import Proof.DriftWindow

@[expose] public section

/-! Quadratic error for the exponential, uniform along the shift. -/
noncomputable section
namespace Zolotarev.Beta
open Set Real MeasureTheory Function BerryEsseen
namespace Bias
variable {b : Bias} {x t n : ℝ}
namespace Near
variable (h : b.Near)
include h

lemma height_bound {N k : ℕ} (hk : k < N) (hp : (N:ℝ)*b.p = k) :
    log (b.height N k) ≤ -b.A/N+0.07/(N:ℝ)^3 := by
  apply (b.log_amp hk hp).2.trans
  have ha : 1/b.p^3 ≤ 16 := by
    have := b.pos
    rw [div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by norm_num) h.1 3]
  have hb : 1/b.q^3 ≤ 8 := by
    have := b.qpos
    rw [div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by norm_num) (show 0.5 ≤ b.q by linarith [b.sum,b.order]) 3]
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hu : (1/b.p^3+1/b.q^3)/(360*(N:ℝ)^3) ≤ 0.07/(N:ℝ)^3 := by
    field_simp [show (N:ℝ) ≠ 0 from hn.ne']
    linarith only [ha,hb]
  linarith

lemma ratio_bound {s : ℝ} (hn : 48 ≤ n) (ht : t ∈ Icc (0:ℝ) 0.30)
    (hs : s ≤ -b.A/n+0.07/n^3) :
    exp (s+b.changeLog n (t/n)) ≤ 1 + (t/(2*b.v)-b.A)/n + 0.15/n^2 := by
  obtain ⟨hy,hd,_⟩ := h.move hn ht
  have hn' : 0 < n := by linarith
  have hv := b.vpos
  have hc := b.change_upper hn'.le hy.1 hy.2 hd
  let w := t/(2*b.v)-b.A+0.002/n
  have hw : s + b.changeLog n (t/n) ≤ w/n := by
    have hh : 0.07/n^3 ≤ 0.002/n^2 := by field_simp;linarith
    unfold w
    linear_combination hs + hc + hh
  have he : t/(2*b.v) ≤ 0.625 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [ht.2,h.variance]
  have hlo : -0.38 ≤ w := by
    unfold w
    linarith only [h.coeff.2,div_nonneg ht.1 (show 0 ≤ 2*b.v by positivity),
      show 0 ≤ 0.002/n by positivity]
  have hup : w ≤ 0.38 := by
    unfold w
    linarith only [h.coeff.1,he,show 0.002/n ≤ 0.001 from (div_le_iff₀ hn').mpr (by linarith)]
  have hw₂ : (w/n)^2 ≤ 0.148/n^2 := by
    rw [div_pow]
    exact div_le_div_of_nonneg_right (by nlinarith only [hlo,hup]) (sq_nonneg _)
  have he' := (exp_sub_one_sub_bounds (show w/n ≤ 1/2 by
    rw [div_le_iff₀ hn'];linarith)).2
  apply (exp_le_exp.mpr hw).trans
  unfold w at *
  linear_combination he' + hw₂

end Near
end Bias
end Zolotarev.Beta
