module

public import Proof.TwoLeft

@[expose] public section

noncomputable section
namespace Zolotarev.Two
open MeasureTheory Set Real BerryEsseen Bridge Cut Truncation Match

def approx (x : ℝ) := 1-x+x^2/2-x^3/6+x^4/24

lemma exp_upper {x : ℝ} (hx : 0 ≤ x) : exp (-x) ≤ approx x := by
  let f (z : ℝ) := approx z * exp z
  have hd (z : ℝ) : HasDerivAt f (z^4/24*exp z) z := by
    have hz := hasDerivAt_id' z
    have ht := ((((hasDerivAt_const z (1:ℝ)).sub hz).add ((hz.pow 2).div_const 2)).sub
      ((hz.pow 3).div_const 6)).add ((hz.pow 4).div_const 24)
    convert ht.mul (Real.hasDerivAt_exp z) using 1
    · rfl
    simp only [Pi.add_apply,Pi.sub_apply,Pi.pow_apply]
    push_cast
    ring
  have hm : Monotone f := monotone_of_deriv_nonneg (fun z => (hd z).differentiableAt)
    (fun z => by rw [(hd z).deriv];positivity)
  have he := hm hx
  rw [exp_neg,← one_div,div_le_iff₀ (exp_pos x)]
  simpa [f,approx] using he

def primitive (b : ℝ) := b-b^3/3+b^5/10-b^7/42+b^9/216
def upperG (b : ℝ) := 1/2+0.5642*primitive b

lemma primitive_deriv (b : ℝ) : HasDerivAt primitive (approx (b^2)) b := by
  have hb := hasDerivAt_id' b
  convert (((hb.sub ((hb.pow 3).div_const 3)).add ((hb.pow 5).div_const 10)).sub
    ((hb.pow 7).div_const 42)).add ((hb.pow 9).div_const 216) using 1
  · rfl
  unfold approx
  push_cast
  ring

lemma G_upper {b : ℝ} (hb : 0 ≤ b) : G b ≤ upperG b := by
  let f (z : ℝ) := √2*primitive z-normalScale*G z
  have hd (z : ℝ) : HasDerivAt f (√2*(approx (z^2)-exp (-(z^2)))) z := by
    have hh := (normal_bell (√2*z)).comp z ((hasDerivAt_id' z).const_mul (√2))
    convert ((primitive_deriv z).const_mul (√2)).sub hh using 1
    · rfl
    rw [mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2),show 2*z^2/2 = z^2 by ring]
    ring
  have hm : Monotone f := monotone_of_deriv_nonneg (fun z => (hd z).differentiableAt)
    (fun z => by rw [(hd z).deriv];exact mul_nonneg (sqrt_nonneg _) (sub_nonneg.mpr (exp_upper (sq_nonneg _))))
  have he := hm hb
  have h0 := gaussianCDF_neg 0
  rw [neg_zero] at h0
  have hz : G 0 = 1/2 := by rw [G,mul_zero];linarith
  dsimp [f] at he
  rw [hz,show primitive 0 = 0 by norm_num [primitive]] at he
  have hp : 0 ≤ primitive b := by
    apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < √2 by positivity)
    have hg : G 0 ≤ G b := measureReal_mono (Iic_subset_Iic.mpr
      (mul_le_mul_of_nonneg_left hb (sqrt_nonneg (2:ℝ))))
    rw [hz] at hg
    linarith only [he,mul_le_mul_of_nonneg_left hg normalScale_pos.le]
  apply le_of_mul_le_mul_left _ normalScale_pos
  rw [upperG]
  linarith only [he,mul_le_mul_of_nonneg_right scale_bounds.2 hp]

end Zolotarev.Two
