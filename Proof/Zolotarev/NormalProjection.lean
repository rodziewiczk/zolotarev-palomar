module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

open scoped RealInnerProductSpace

/-!
A quadratic envelope for positive excess above a threshold. The two
prescribed projections are those of a translated normal, and the proof
works in an arbitrary real inner product space.
-/

noncomputable section
namespace Zolotarev.NormalProjection

open Real

lemma exp_gap {x : ℝ} (hx : 0 ≤ x) : 0 ≤ (exp x-2)^2-1+2*x := by
  let f (z : ℝ) := (exp z-2)^2-1+2*z
  have hd (z : ℝ) : HasDerivAt f (2*(exp z-1)^2) z := by
    convert ((((hasDerivAt_exp z).sub_const 2).pow 2).sub_const 1).add
      ((hasDerivAt_id' z).const_mul 2) using 1
    ring
  have hm : Monotone f := monotone_of_deriv_nonneg (fun z => (hd z).differentiableAt)
    (fun z => by rw [(hd z).deriv]; positivity)
  have he : f 0 = 0 := by norm_num [f]
  exact he.symm.le.trans (hm hx)

lemma tail_square {x : ℝ} (hx : 0 ≤ x) :
    1-(1+2*x)*(exp (-x))^2 ≤ 2*(1-exp (-x))^2 := by
  have hh := exp_gap hx
  rw [exp_neg]
  field_simp
  linarith

lemma positive_envelope {x L M N : ℝ} (hx : 0 ≤ x) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (h : L+(1-exp (-x))*M ≤ exp (-x)*N) : L ≤ N-M*x := by
  have he : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
  have hu := mul_le_mul_of_nonneg_left h (exp_pos x).le
  have hv : exp x*L+(exp x-1)*M ≤ N := by
    linear_combination hu + (M+N)*he
  have ha := add_one_le_exp x
  linarith [mul_le_mul_of_nonneg_right ha hM,
    mul_le_mul_of_nonneg_right (show 1 ≤ exp x by linarith) hL]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e₀ e₁ f g r : E} {A B T h : ℝ}

structure Frame (e₀ e₁ : E) : Prop where
  first : ‖e₀‖ = 1
  second : ‖e₁‖ = 1
  cross : ⟪e₀,e₁⟫ = 0

structure Normal (e₀ e₁ g : E) (h : ℝ) : Prop where
  unit : ‖g‖ = 1
  first : ⟪g,e₀⟫ = exp (-(h^2/2))
  second : ⟪g,e₁⟫ = h*exp (-(h^2/2))

def tail (e₀ e₁ g : E) (h : ℝ) :=
  g-(exp (-(h^2/2)) • e₀+(h*exp (-(h^2/2))) • e₁)

theorem tail_norm_sq (he : Frame e₀ e₁) (hg : Normal e₀ e₁ g h) :
    ‖tail e₀ e₁ g h‖^2 = 1-(1+h^2)*(exp (-(h^2/2)))^2 := by
  rw [tail,norm_sub_sq_real,norm_add_sq_real,inner_add_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,
    he.cross,hg.first,hg.second,hg.unit,norm_smul,norm_smul,he.first,he.second]
  simp only [Real.norm_eq_abs,mul_one,sq_abs]
  ring

theorem tail_norm (he : Frame e₀ e₁) (hg : Normal e₀ e₁ g h) :
    ‖tail e₀ e₁ g h‖ ≤ √2*(1-exp (-(h^2/2))) := by
  have hx : 0 ≤ h^2/2 := by positivity
  have hn := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hx))
  apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) hn)
  rw [tail_norm_sq he hg,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hh := tail_square hx
  rwa [show 2*(h^2/2)=h^2 by ring] at hh

theorem envelope (he : Frame e₀ e₁) (hg : Normal e₀ e₁ g h)
    (hf : f=A • e₀+B • e₁+r) (h₀ : ⟪r,e₀⟫ = 0) (h₁ : ⟪r,e₁⟫ = 0)
    (hT : √2*‖r‖ ≤ T) (hL : 0 ≤ ⟪f,g⟫-T) :
    ⟪f,g⟫-T ≤ A-T+B*h-(T-√2*‖r‖)*h^2/2 := by
  have hh : ⟪r,tail e₀ e₁ g h⟫ = ⟪r,g⟫ := by
    rw [tail,inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      h₀,h₁,mul_zero,mul_zero,zero_add,sub_zero]
  have hr := (real_inner_le_norm r (tail e₀ e₁ g h)).trans
    (mul_le_mul_of_nonneg_left (tail_norm he hg) (norm_nonneg r))
  rw [hh] at hr
  have hu : ⟪f,g⟫ = (A+B*h)*exp (-(h^2/2))+⟪r,g⟫ := by
    rw [hf,inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_comm g e₀,real_inner_comm g e₁,hg.first,hg.second]
    ring
  rw [mul_div_assoc]
  apply positive_envelope (by positivity) hL (sub_nonneg.mpr hT)
  linarith

end Zolotarev.NormalProjection
