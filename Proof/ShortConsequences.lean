module

public import Proof.ShortPriceCover

@[expose] public section

/-! Reduction from the iid law to upper bounds on two real functions.
The first comparison for four only restricts the second moment. Once
it is restricted the same variance interval supports both later tests. -/

noncomputable section
namespace Zolotarev.Short
open MeasureTheory Match Phase Frequency Band Set Real BerryEsseen
open Seven.Comparison (norm_K k_bound)
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {H d : ℝ}


theorem three_cost (hm : Standard μ) (hw : Three.FirstWindow μ H)
    (ha : Three.Above μ H) : 0.075 * excess μ ≤ roomThree μ H :=
  (mul_le_mul_of_nonneg_right (Grid.price_three hm H hw.1) hm.excess_nonneg).trans
    (retained_three hm hw ha)

def major (μ : Measure ℝ) (H : ℝ) :=
  U μ (Fourier.k μ H) 0.39508 (gaussianCDF (H/2))

def full (μ : Measure ℝ) (H : ℝ) :=
  V μ (Fourier.k μ H) 0.39508 (gaussianCDF (H/2))

def Bound (a b : ℝ) (μ : Measure ℝ) (H : ℝ) :=
  a*(4*excess μ)+(max (√(major μ H-full μ H)-b*(4*excess μ)) 0)^2 ≤ major μ H

lemma outer (hm : Standard μ) (hw : Four.FirstWindow μ H)
    (ha : Four.Above μ H) : Bound 0.085 1.11 μ H := by
  obtain ⟨hl,hu⟩ := Grid.price_outer hm H hw.1
  exact retained_four hm hw ha hw.2.2.1 hl (by norm_num) hu

lemma inner_bound (hm : Standard μ) (hw : Four.FirstWindow μ H)
    (ha : Four.Above μ H) (hp : p μ ∈ Icc (0.35:ℝ) 0.39) :
    Bound 0.104 1.03 μ H := by
  obtain ⟨hl,hu⟩ := Grid.price_inner hm H hp
  exact retained_four hm hw ha hw.2.2.1 hl (by norm_num) hu

lemma final_bound (hm : Standard μ) (hw : Four.FirstWindow μ H)
    (ha : Four.Above μ H) (hp : p μ ∈ Icc (0.35:ℝ) 0.39)
    (he : excess μ ≤ 0.055) : Bound 0.126 1.01 μ H := by
  obtain ⟨hl,hu⟩ := Grid.price_final hm H hp
  exact retained_four hm hw ha he hl (by norm_num) hu

omit [IsProbabilityMeasure μ] in
lemma Bound.test {a b t x : ℝ} (h : Bound a b μ H) (ha : 0 < a) (hb : 0 < b)
    (ht : t ∈ Ioc (0:ℝ) 1) (hx : x ≤ 4*excess μ) (h₀ : 0 ≤ x) :
    0 ≤ Joint.test (Joint.floor a t x) (Joint.threshold a t b) (major μ H) (full μ H) :=
  Joint.joint ha hb ht (score_order μ _ _ _) hx h₀ h

end Zolotarev.Short
