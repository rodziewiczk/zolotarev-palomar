module

public import Proof.UniformSignal
public import Proof.UniformReduction

@[expose] public section

/-! A purely scalar sufficient condition. Only the Bernoulli parameter
and the distance of the threshold from the mean occur here. -/
noncomputable section
namespace Zolotarev.Uniform
open MeasureTheory Set Real BerryEsseen Match Phase Frequency Seven.Comparison Seven.Tariff

variable {d n k : ℕ} {D a s t u : ℝ}

open Bridge Zolotarev.Small

def reflected (n : ℕ) (v : ℝ) :=
  ∫ s in half, ‖prawitzKernelK2 (1-s)‖ * (√(1 - v*aProfile s))^n

def surplus (n : ℕ) (c p z : ℝ) :=
  let v := p*(1-p)
  n * (√n * (lowerHalf n p (n*p+z) + reflected n v - gaussianCDF (z/√(n*v))) -
    c * Cut.binaryThird p)

def Scalar (n : ℕ) (c : ℝ) : Prop :=
  ∀ p : ℝ, p ∈ Ioo (0:ℝ) 1 → 0.13 ≤ p*(1-p) → ∀ z : ℝ,
    0 < surplus n c p z → Localized p z (surplus n c p z)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

lemma matched_reflection (hm : Standard μ) :
    A d (period μ) = reflected (sampleSize d) (p μ*(1-p μ)) := by
  have he : p μ*(1-p μ) = r μ^2 := by rw [hm.r_sq,show 1-p μ = q μ by linarith [hm.p_add_q]]
  rw [A,reflected,he]
  refine setIntegral_congr_fun measurableSet_Ioo (fun s _ => ?_)
  rw [aDensity,period,div_pow,one_pow,one_div,div_inv_eq_mul,mul_comm (aProfile _)]

lemma surplus_eq (hm : Standard μ) (H c : ℝ) :
    surplus (sampleSize d) c (p μ) (H*r μ) =
    sampleSize d * room d c μ H := by
  have hr := hm.r_pos
  have he : p μ*(1-p μ) = r μ^2 := by rw [hm.r_sq,show 1-p μ = q μ by linarith [hm.p_add_q]]
  have hn : 0 < (sampleSize d:ℝ) := by unfold sampleSize;positivity
  have hv : H*r μ/√(sampleSize d*(p μ*(1-p μ))) = H/√(sampleSize d) := by
    rw [he,sqrt_mul hn.le,sqrt_sq hr.le]
    field_simp
  have hb : Cut.binaryThird (p μ) = B μ := by
    rw [Cut.binaryThird,B,r,show q μ=1-p μ by linarith [hm.p_add_q]]
  simp only [surplus,room,reference,refAt,matched_lower hm,← matched_reflection hm,hv,hb]

lemma variance_min (hm : Standard μ) (hb : B μ < 2) : 0.13 ≤ p μ*(1-p μ) := by
  have hh := binary_period hm
  rw [period,div_eq_iff hm.r_pos.ne'] at hh
  have hr : 0.361 ≤ r μ := by
    by_contra! h
    nlinarith [hm.r_pos,mul_lt_mul_of_pos_right hb hm.r_pos]
  rw [show 1-p μ = q μ by linarith [hm.p_add_q],← hm.r_sq]
  nlinarith

theorem scalar_reference {c : ℝ} (h : Scalar (sampleSize d) c) : ReferenceBound d c := by
  intro P hP hb H hu
  have hm := standard_iff.mp hP
  have hp : p P ∈ Ioo (0:ℝ) 1 := ⟨hm.p_pos,by linarith [hm.q_pos,hm.p_add_q]⟩
  have he := h _ hp (variance_min hm hb) (H*r P)
  rw [surplus_eq hm] at he
  exact he (mul_pos (by unfold sampleSize;positivity) hu)

theorem scalar_equality {c : ℝ} (hn : 19 ≤ n)
    (hc : 0.4075 ≤ c) (hl : c ≤ CQ n) (h : Scalar n c) :
    optimalConstant n = CQ n := by
  apply for_size hn hc hl
  apply scalar_reference
  rwa [show sampleSize (n-3) = n by unfold sampleSize;omega]

end Zolotarev.Uniform
