module

public import Proof.SevenAllowance
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

/-!
Each power of order at least three of the square root is convex. In the coordinate
x = 1/4 - v, a chord between two control points admits a quadratic
upper bound if a tangent to that quadratic covers both endpoints.
-/

noncomputable section
namespace Zolotarev.Seven.Direct

open MeasureTheory Set Real BerryEsseen Comparison Frequency FP Tariff Match
variable {s x D v y z : ℝ}

variable {a b : ℝ}

variable (idx : ℕ)

lemma root_power (hx : 0 ≤ x) : (√x)^(sampleSize idx) = x ^ (sampleSize idx/2:ℝ) := by
  rw [sqrt_eq_rpow,← rpow_mul_natCast hx]
  congr 1
  ring

lemma chord_weight (hy : y ≤ 1/4) (hz : z ≤ 1/4)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1) (hv : v = a*y+b*z)
    (ht : s ∈ half) :
    weight idx v s ≤ a*weight idx y s + b*weight idx z s := by
  have he : v ≤ 1/4 := by nlinarith
  have hw := (convexOn_rpow (by unfold sampleSize; push_cast; linarith [Nat.cast_nonneg (α := ℝ) idx] : (1:ℝ) ≤ sampleSize idx/2)).2
    (show 1-y*aProfile s ∈ Ici (0:ℝ) from sub_nonneg.mpr (inside ht hy))
    (show 1-z*aProfile s ∈ Ici (0:ℝ) from sub_nonneg.mpr (inside ht hz)) ha hb hs
  simp only [smul_eq_mul] at hw
  rw [show a*(1-y*aProfile s)+b*(1-z*aProfile s) = 1-v*aProfile s by
    rw [hv]; linear_combination hs] at hw
  rw [weight,weight,weight,root_power idx (sub_nonneg.mpr (inside ht he)),
    root_power idx (sub_nonneg.mpr (inside ht hy)),root_power idx (sub_nonneg.mpr (inside ht hz))]
  linarith only [mul_le_mul_of_nonneg_left hw (norm_nonneg (prawitzKernelK2 (1-s)))]

lemma chord_integral (hy : y ∈ Ioc (0:ℝ) (1/4)) (hz : z ∈ Ioc (0:ℝ) (1/4))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1) (hv : v = a*y+b*z) :
    allowanceAt idx v ≤ a*allowanceAt idx y + b*allowanceAt idx z := by
  have he : 0 < v := by
    rcases eq_or_lt_of_le ha with hh|hh
    · rw [← hh,zero_add] at hs
      rw [hv,← hh,zero_mul,zero_add,hs,one_mul]
      exact hz.1
    · rw [hv]
      exact add_pos_of_pos_of_nonneg (mul_pos hh hy.1) (mul_nonneg hb hz.1.le)
  have hi := (weight_int idx hy.1).const_mul a
  have hj := (weight_int idx hz.1).const_mul b
  have h := setIntegral_mono_on (weight_int idx he) (hi.add hj)
    measurableSet_Ioo (fun _ ht => chord_weight idx hy.2 hz.2 ha hb hs hv ht)
  change (∫ s in half, weight idx v s) ≤ ∫ s in half, a*weight idx y s + b*weight idx z s at h
  rw [integral_add hi hj,integral_const_mul,integral_const_mul] at h
  exact h

def curve (a₀ a₁ a₂ x : ℝ) := a₀+a₁*x+a₂*x^2
def tangent (a₀ a₁ a₂ t x : ℝ) := a₀+a₁*x+a₂*(2*t*x-t^2)

lemma segment {a₀ a₁ a₂ t : ℝ} (hc₂ : 0 ≤ a₂) (hy : 0 ≤ y) (hz : z < 1/4) (hyz : y < z)
    (h₁ : allowanceAt idx (1/4-y) ≤ tangent a₀ a₁ a₂ t y) (h₂ : allowanceAt idx (1/4-z) ≤ tangent a₀ a₁ a₂ t z)
    (hx : x ∈ Icc y z) : allowanceAt idx (1/4-x) ≤ curve a₀ a₁ a₂ x := by
  let c := (z-x)/(z-y)
  let d := (x-y)/(z-y)
  have hc : 0 ≤ c := div_nonneg (by linarith [hx.2]) (by linarith)
  have hd : 0 ≤ d := div_nonneg (by linarith [hx.1]) (by linarith)
  have hne : z-y ≠ 0 := by linarith
  have hsum : c+d=1 := by unfold c d; field_simp; ring
  have he : c*y+d*z=x := by unfold c d; field_simp; ring
  refine (chord_integral idx (show 1/4-y ∈ Ioc (0:ℝ) (1/4) from ⟨by linarith,by linarith⟩)
    (show 1/4-z ∈ Ioc (0:ℝ) (1/4) from ⟨by linarith,by linarith⟩) hc hd hsum
    (show 1/4-x=c*(1/4-y)+d*(1/4-z) by linarith only [hsum,he])).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ hc) (mul_le_mul_of_nonneg_left h₂ hd)).trans ?_
  rw [tangent,tangent,curve]
  linear_combination (a₀-a₂*t^2)*hsum + (a₁+2*a₂*t)*he + mul_nonneg hc₂ (sq_nonneg (x-t))

end Zolotarev.Seven.Direct
