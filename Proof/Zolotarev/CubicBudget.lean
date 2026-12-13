module

public import Proof.Zolotarev.Noise

@[expose] public section

/-!
Cubic budgets on the two rays. The signed expansion, after integration,
costs exactly the centered first moment and the designated fraction of
the second moment.
-/

noncomputable section
namespace Zolotarev.Cut

open MeasureTheory Set

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s : Rates} {p e : ℝ}

lemma Noise.signed_budget (h : Noise ν) (hA : 0 ≤ s.A)
    (p : ℝ) (he : e^2=1) :
    (∫ u, s.budget p (e*u) ∂ν) ≤ s.A*(displaced ν p e-p^3-s.B*second ν) := by
  have hw (u : ℝ) : s.budget p (e*u) =
      s.A*((p+e*u)^3-p^3-(3*p^2*e)*u-s.B*u^2) := by
    have hu : (e*u)^2 = u^2 := by rw [mul_pow,he,one_mul]
    rw [Rates.budget,hu]
    linear_combination -(s.A*(3*p*u^2+e*u^3))*he
  have hi : Integrable (fun u => (p+e*u)^3) ν :=
    (h.int_displaced p e).mono' (by fun_prop)
      (Filter.Eventually.of_forall (fun u => by simp [Real.norm_eq_abs]))
  have hj : Integrable (fun u => (p+e*u)^3-p^3) ν := hi.sub (integrable_const _)
  have hk : Integrable (fun u => (p+e*u)^3-p^3-(3*p^2*e)*u) ν :=
    hj.sub (h.int_id.const_mul _)
  have hh : (∫ u, (p+e*u)^3 ∂ν) ≤ displaced ν p e := by
    apply integral_mono hi (h.int_displaced p e)
    intro u
    dsimp only
    rw [← abs_pow]
    exact le_abs_self _
  simp_rw [hw]
  rw [integral_const_mul,integral_sub hk (h.int_sq.const_mul _),
    integral_sub hj (h.int_id.const_mul _),integral_sub hi (integrable_const _),
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul,
    h.center,mul_zero,sub_zero]
  unfold second
  gcongr

def massThird (μ ν : Measure ℝ) (p : ℝ) :=
  (1-p)*displaced μ p (-1) + p*displaced ν (1-p) 1

def variance (μ ν : Measure ℝ) (p : ℝ) := (1-p)*second μ + p*second ν

def binaryMass (p : ℝ) := p*(1-p)*(1-2*p*(1-p))

def Rates.expectedBudget (s : Rates) (μ ν : Measure ℝ) (p : ℝ) :=
  (1-p)*(∫ u, s.budget p (-u) ∂μ) + p*(∫ u, s.budget (1-p) u ∂ν)

theorem expected_budget (hμ : Noise μ) (hν : Noise ν) (hp : p ∈ Icc (0:ℝ) 1)
    (hA : 0 ≤ s.A) :
    s.expectedBudget μ ν p ≤
      s.A*(massThird μ ν p-binaryMass p-s.B*variance μ ν p) := by
  have hi := hμ.signed_budget hA p (e := -1) (by norm_num)
  have hj := hν.signed_budget hA (1-p) (e := 1) (by norm_num)
  simp only [neg_one_mul] at hi
  simp only [one_mul] at hj
  unfold Rates.expectedBudget massThird binaryMass variance
  refine (add_le_add (mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hp.2))
    (mul_le_mul_of_nonneg_left hj hp.1)).trans ?_
  exact le_of_eq (by ring)

end Zolotarev.Cut
