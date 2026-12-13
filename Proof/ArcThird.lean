module

public import Proof.ArcMatch
public import Proof.SevenAllowanceConvex

@[expose] public section

/-! Convexity on the reflected final third in the variance coordinate. -/

noncomputable section
namespace Zolotarev.Arc

open MeasureTheory Set Real BerryEsseen Seven.Direct Seven.Comparison
open Seven.Direct.Grid

variable {s x : ℝ} {a k : ℕ}


open Match Phase Band
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {H : ℝ}

open Frequency Seven.FP Seven.Tariff

def third (idx : ℕ) (v : ℝ) := ∫ s in Ioo (0:ℝ) (1/3), weight idx v s

lemma third_int (idx : ℕ) {v : ℝ} (hv : 0 < v) :
    IntegrableOn (weight idx v) (Ioo 0 (1/3)) :=
  (weight_int idx hv).mono_set (Ioo_subset_Ioo le_rfl (by norm_num))

lemma third_eq (idx : ℕ) (hm : Standard μ) (H : ℝ) :
    tail (sampleSize idx) μ H = third idx (r μ ^ 2) := by
  have hi := Short.upper_int (f := fun s => ‖F μ s‖^(sampleSize idx))
    (by have := Short.continuous_F hm; fun_prop) μ H
  obtain ⟨_,he⟩ := Short.Grid.reverse_top hi
  rw [tail,he,integral_Ioc_eq_integral_Ioo,third]
  refine setIntegral_congr_fun measurableSet_Ioo ?_
  intro s hs
  have hr := hm.r_pos
  have hh : ‖F μ (1-s)‖^2 = 1 - r μ ^ 2 * aProfile s := by
    rw [F,binary_square hm,show y (1-s)*r μ*period μ = y (1-s) by unfold period; field_simp,
      Short.Grid.reflected_cos,aProfile,ite_eq_left (by linarith [hs.2])]
    unfold y
    ring
  dsimp only
  rw [weight,← hh,Real.sqrt_sq (norm_nonneg _),Fourier.k,norm_K]

variable {v y z a b : ℝ}
variable (idx : ℕ)

lemma third_chord (hy : y ∈ Ioc (0:ℝ) (1/4)) (hz : z ∈ Ioc (0:ℝ) (1/4))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1) (hv : v = a*y+b*z) :
    third idx v ≤ a*third idx y + b*third idx z := by
  have he : 0 < v := by
    rcases eq_or_lt_of_le ha with hh|hh
    · rw [← hh,zero_add] at hs
      rw [hv,← hh,zero_mul,zero_add,hs,one_mul]
      exact hz.1
    · rw [hv]
      exact add_pos_of_pos_of_nonneg (mul_pos hh hy.1) (mul_nonneg hb hz.1.le)
  have hi := (third_int idx hy.1).const_mul a
  have hj := (third_int idx hz.1).const_mul b
  have h := setIntegral_mono_on (third_int idx he) (hi.add hj)
    measurableSet_Ioo (fun _ ht => chord_weight idx hy.2 hz.2 ha hb hs hv ⟨ht.1,by linarith [ht.2]⟩)
  change (∫ s in Ioo (0:ℝ) (1/3), weight idx v s) ≤ ∫ s in Ioo (0:ℝ) (1/3), a*weight idx y s + b*weight idx z s at h
  rw [integral_add hi hj,integral_const_mul,integral_const_mul] at h
  exact h

lemma third_segment {a₀ a₁ a₂ t : ℝ} (hc₂ : 0 ≤ a₂) (hy : 0 ≤ y) (hz : z < 1/4) (hyz : y < z)
    (h₁ : third idx (1/4-y) ≤ tangent a₀ a₁ a₂ t y) (h₂ : third idx (1/4-z) ≤ tangent a₀ a₁ a₂ t z)
    (hx : x ∈ Icc y z) : third idx (1/4-x) ≤ curve a₀ a₁ a₂ x := by
  let c := (z-x)/(z-y)
  let d := (x-y)/(z-y)
  have hc : 0 ≤ c := div_nonneg (by linarith [hx.2]) (by linarith)
  have hd : 0 ≤ d := div_nonneg (by linarith [hx.1]) (by linarith)
  have hne : z-y ≠ 0 := by linarith
  have hsum : c+d=1 := by unfold c d; field_simp; ring
  have he : c*y+d*z=x := by unfold c d; field_simp; ring
  refine (third_chord idx (show 1/4-y ∈ Ioc (0:ℝ) (1/4) from ⟨by linarith,by linarith⟩)
    (show 1/4-z ∈ Ioc (0:ℝ) (1/4) from ⟨by linarith,by linarith⟩) hc hd hsum
    (show 1/4-x=c*(1/4-y)+d*(1/4-z) by linarith only [hsum,he])).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ hc) (mul_le_mul_of_nonneg_left h₂ hd)).trans ?_
  rw [Seven.Direct.tangent,Seven.Direct.tangent,curve]
  linear_combination (a₀-a₂*t^2)*hsum + (a₁+2*a₂*t)*he + mul_nonneg hc₂ (sq_nonneg (x-t))


end Zolotarev.Arc
