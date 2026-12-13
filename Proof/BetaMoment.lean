module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace Zolotarev.Beta
open Set Real MeasureTheory Filter
open scoped Topology

variable {n : ℝ}

lemma linear_exp (hn : 0 < n) :
    IntegrableOn (fun s : ℝ => s*exp (-(n*s))) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), s*exp (-(n*s))) = 1/n^2 := by
  let f (s : ℝ) := -((n*s+1)*exp (-(n*s)))/n^2
  have hd (s : ℝ) : HasDerivAt f (s*exp (-(n*s))) s := by
    have hu := (hasDerivAt_id' s).const_mul n
    unfold f
    convert (((hu.add_const 1).mul hu.neg.exp).neg.div_const (n^2)) using 1
    norm_num
    field_simp
    ring
  have ht : Tendsto (fun s : ℝ => n*s) atTop atTop := tendsto_const_nhds.pos_mul_atTop hn tendsto_id
  have he : Tendsto f atTop (𝓝 0) := by
    have h₁ := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ht
    have h₂ := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp ht
    apply (show Tendsto _ _ (𝓝 (0:ℝ)) from (by
      simpa only [zero_add,neg_zero,zero_div] using ((h₁.add h₂).neg.div_const (n^2)))).congr'
    filter_upwards with u
    simp only [Function.comp_apply,f]
    ring
  have hi : IntegrableOn (fun s : ℝ => s*exp (-(n*s))) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun s _ => hd s) (fun s hs =>
      mul_nonneg (show 0 ≤ s from (mem_Ioi.mp hs).le) (exp_pos _).le) he
  refine ⟨hi,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ => hd s) hi he]
  simp [f, neg_div, one_div]

lemma affine_exp (hn : 0 < n) (A B : ℝ) :
    IntegrableOn (fun s => exp (-(n*s))*(A-B*s)) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), exp (-(n*s))*(A-B*s)) = A/n-B/n^2 := by
  have he : (fun s => exp (-(n*s))*(A-B*s)) =
      (fun s => A*exp (-n*s)-B*(s*exp (-(n*s)))) := by
    funext s
    rw [neg_mul]
    ring
  rw [he]
  have hi := (integrableOn_exp_mul_Ioi (neg_neg_of_pos hn) 0).const_mul A
  have hj := (linear_exp hn).1.const_mul B
  refine ⟨hi.sub hj,?_⟩
  rw [integral_sub hi hj,integral_const_mul,integral_const_mul,
    integral_exp_mul_Ioi (neg_neg_of_pos hn),(linear_exp hn).2]
  rw [mul_zero,exp_zero]
  ring

end Zolotarev.Beta
