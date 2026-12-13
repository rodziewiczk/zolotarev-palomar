module

public import Proof.SevenMove

@[expose] public section

/-!
Sharp elementary bounds for the cotangent surplus on the half band.
The lower bound follows by differentiating twice in succession.
-/

noncomputable section
namespace Zolotarev.Seven.Tariff

open MeasureTheory Set Real BerryEsseen Comparison Frequency FP
variable {s x D : ℝ}

def dl (x : ℝ) := x/3+x^3/45
def du (x : ℝ) := dl x+0.003*x^5

lemma cot_polynomial (hx : 0 ≤ x) (hu : x^2 ≤ 5/2) :
    x^3*(1/3-x^2/30+x^4/840) ≤ du x*x*(x-x^3/6+x^5/120-x^7/5040) := by
  have hh : 0 ≤ 5/2-x^2 := by linarith
  rw [← sub_nonneg]
  convert (show 0 ≤ x^7*(91825 + 524650*(5/2-x^2) + 29260*(5/2-x^2)^2 +
      1080*(5/2-x^2)^3)/1814400000 by positivity) using 1
  unfold du dl
  ring

lemma cot_upper (hx : 0 < x) (hu : x ≤ π/2) :
    1/x-Real.cos x/Real.sin x ≤ du x := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hx (by linarith [pi_pos])
  have hx' : x^2 ≤ 5/2 := by nlinarith [pi_lt_d2]
  rw [div_sub_div _ _ hx.ne' hs.ne',div_le_iff₀ (mul_pos hx hs)]
  have he := (sin_sub_mul_cos_le_septic hx.le).trans (cot_polynomial hx.le hx')
  linarith only [he,mul_le_mul_of_nonneg_left (septic_le_sin_of_nonneg hx.le)
    (show 0 ≤ du x*x by unfold du dl; positivity)]

lemma cot_lower (hx : 0 < x) (hu : x ≤ π/2) :
    dl x ≤ 1/x-Real.cos x/Real.sin x := by
  let f (z : ℝ) := sin z-z*cos z-(z^2/3+z^4/45)*sin z
  have hmono : MonotoneOn f (Icc 0 (π/2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 _) (by unfold f; fun_prop)
      (by unfold f; fun_prop) ?_
    intro z hz
    rw [interior_Icc] at hz
    have hl := hz.1
    have hp : z < π := by linarith [hz.2,pi_pos]
    have hs := Real.sin_pos_of_pos_of_lt_pi hl hp
    have hc := Smoothing.cot_low hl hp
    rw [div_sub_div _ _ hl.ne' hs.ne',le_div_iff₀ (mul_pos hl hs)] at hc
    have hd : HasDerivAt f (z/3*(sin z-z*cos z-z^2/3*sin z)+z^3/45*(sin z-z*cos z)) z := by
      convert ((Real.hasDerivAt_sin z).sub ((hasDerivAt_id' z).mul
        (Real.hasDerivAt_cos z))).sub (((((hasDerivAt_id' z).pow 2).div_const 3).add
          (((hasDerivAt_id' z).pow 4).div_const 45)).mul (Real.hasDerivAt_sin z)) using 1
      dsimp
      ring
    rw [hd.deriv]
    exact add_nonneg (mul_nonneg (by positivity) (by linarith))
      (mul_nonneg (by positivity) (sin_sub_mul_cos_nonneg hl.le hp.le))
  have he := hmono ⟨le_rfl,by positivity⟩ ⟨hx.le,hu⟩ hx.le
  have hs := Real.sin_pos_of_pos_of_lt_pi hx (by linarith [pi_pos])
  rw [div_sub_div _ _ hx.ne' hs.ne',le_div_iff₀ (mul_pos hx hs)]
  simp only [f,Real.sin_zero,Real.cos_zero] at he
  unfold dl
  linarith

lemma cot_domain (hs : s ∈ half) : 0 < π*s ∧ π*s ≤ π/2 :=
  ⟨mul_pos pi_pos hs.1,by nlinarith [pi_pos,hs.2]⟩

lemma gap_signs (hs : s ∈ half) :
    cotGap s ≤ π*s*(1-s)*(1+cotGap s^2) ∧ s*(1-s)*cotGap s ≤ 1/π := by
  obtain ⟨hl,hu⟩ := cot_domain hs
  have ha := hs.1
  have hb : 0 ≤ 1-s := by linarith [hs.2]
  have hq : (π*s)^2 ≤ 5/2 := by nlinarith [Real.pi_lt_d2]
  have ht := cot_upper hl hu
  change cotGap s ≤ du (π*s) at ht
  have hv : cotGap s ≤ π*s/2 := by
    unfold du dl at ht
    linarith only [ht,hl,mul_le_mul_of_nonneg_left hq hl.le,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hq 2) hl.le]
  constructor
  · have hc : π*s/2 ≤ π*s*(1-s) := by nlinarith [hs.2]
    exact hv.trans (hc.trans (le_mul_of_one_le_right (by positivity) (by nlinarith)))
  · have hh : s*(1-s) ≤ 1/4 := by nlinarith [sq_nonneg (s-1/2)]
    have hk : s*(1-s)*cotGap s ≤ 1/4 :=
      (mul_le_of_le_one_right (by positivity) (gap_bound hs).2).trans hh
    exact hk.trans ((le_div_iff₀ pi_pos).mpr (by linarith [pi_lt_d2]))

end Zolotarev.Seven.Tariff
