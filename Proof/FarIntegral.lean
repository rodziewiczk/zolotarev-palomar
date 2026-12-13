module

public import Proof.FarBoth
public import Proof.IntegralCover

@[expose] public section

/-! A single analytic tail estimate uniform in all parameters. -/
noncomputable section
namespace Zolotarev.Projection
open Real Set
variable {v y X d Y R : ℝ} {P : Point}
open Filter MeasureTheory
open scoped Topology
variable {n : ℕ} {u p w : ℝ} {mode : Bool} {J W : Box}

def farAnti (u : ℝ) := -200*u^10*exp (-u^2/3)
def farMajor (u : ℝ) := (400/3*u^11-2000*u^9)*exp (-u^2/3)

lemma far_deriv (u : ℝ) : HasDerivAt farAnti (farMajor u) u := by
  have he := (((hasDerivAt_id' u).pow 2).neg.div_const 3).exp
  unfold farAnti farMajor
  convert ((((hasDerivAt_id' u).pow 10).const_mul (-200)).mul he) using 1
  norm_num
  ring

lemma far_limit : Tendsto farAnti atTop (𝓝 0) := by
  have hu : Tendsto (fun u : ℝ => u^2/3) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).atTop_div_const (by norm_num)
  have he := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 5).comp hu).const_mul (-200*3^5)
  apply (show Tendsto _ _ (𝓝 (0:ℝ)) from (by simpa only [mul_zero] using he)).congr'
  filter_upwards with u
  simp only [Function.comp_apply,farAnti,neg_div]
  ring

lemma far_le (hu : 12 < u) : 648*u^10*exp (-u^2/3) ≤ farMajor u := by
  have hh : 648*u ≤ 400/3*u^2-2000 := by nlinarith
  have hp : 0 < u := by linarith
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  linarith only [mul_le_mul_of_nonneg_right hh (pow_pos hp 9).le]

lemma far_integral : IntegrableOn farMajor (Ioi 12) ∧
    (∫ u in Ioi (12:ℝ), farMajor u) ≤ 0.0000001 := by
  have hi : IntegrableOn farMajor (Ioi 12) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun u _ => far_deriv u)
      (fun u hu => le_trans (by positivity) (far_le hu)) far_limit
  refine ⟨hi,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ => far_deriv u) hi far_limit]
  have hh : 2.7 ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
  have he := pow_le_pow_left₀ (by norm_num) hh 48
  rw [← exp_nat_mul] at he
  norm_num only [Nat.cast_ofNat,mul_one] at he
  rw [farAnti,show (-(12:ℝ)^2/3) = -48 by norm_num,exp_neg]
  simp only [zero_sub,← neg_mul,neg_neg]
  rw [← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [he]

theorem Window.finish (h : Window n p v w mode J W) {L : ℝ}
    (hc : Cover (need mode n p v w) (Ioc 0 12) L) :
    Cover (need mode n p v w) (Ioi 0) (L+0.0000001) :=
  hc.finish (cover_of measurableSet_Ioi far_integral.1
    (fun _ hu => (h.far hu).trans (far_le hu)) far_integral.2) (by norm_num)

end Zolotarev.Projection
