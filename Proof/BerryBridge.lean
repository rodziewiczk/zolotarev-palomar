module

public import Proof.Zolotarev.Characteristic
public import Proof.Zolotarev.Product
public import BerryEsseen.Probability.Basic
public import BerryEsseen.Probability.CommonNoiseLaw

@[expose] public section

/-!
Optional compatibility theorems with the pinned BerryEsseen snapshot.
The existing source files are read from a separate checkout.
-/

noncomputable section
namespace Zolotarev.Bridge

open MeasureTheory BerryEsseen BerryEsseen.Mixture

variable {P : ProbabilityMeasure ℝ}

theorem standard_iff :
    StandardizedLaw P ↔ Match.Standard (P : Measure ℝ) :=
  ⟨fun h => ⟨h.integrable_abs_cube,h.mean_zero,h.second_moment_one⟩,
   fun h => ⟨h.third,h.mean,h.second⟩⟩

theorem charFun_bound (h : StandardizedLaw P) (t : ℝ) :
    ‖charFun (P : Measure ℝ) t - charFun (Match.binary P) t‖ ≤
      (thirdAbsoluteMoment P - Match.B P) * |t|^3 / 6 :=
  (standard_iff.mp h).charFun_bound t

theorem moments {ν₀ ν₁ : Measure ℝ} [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    {η : ℝ}
    (hi₀ : Integrable (fun x => x ^ 2) ν₀) (hi₁ : Integrable (fun x => x ^ 2) ν₁)
    (hm₀ : (∫ x, x ∂ν₀) = 0) (hm₁ : (∫ x, x ∂ν₁) = 0)
    (ho₀ : ∀ᵐ x ∂ν₀, x ≤ η) (ho₁ : ∀ᵐ x ∂ν₁, η ≤ 1 + x)
    (n : ℕ) (t p : ℝ) :
    let l := Cut.L (Cut.coord n) η t
    let W := fun ω => commonNoiseSum n (l ω) (fun i => (ω i).1) (fun i => (ω i).2)
    (∫ ω, W ω ∂pairedNoiseLaw ν₀ ν₁ n) = 0 ∧
    (∫ ω, W ω ^ 2 ∂pairedNoiseLaw ν₀ ν₁ n) =
      n * ((1-p) * Cut.second ν₀ + p * Cut.second ν₁) +
      (Cut.second ν₁ - Cut.second ν₀) *
        ((∫ ω, (l ω : ℝ) ∂pairedNoiseLaw ν₀ ν₁ n) - n * p) :=
  Cut.product_moments hi₀ hi₁ hm₀ hm₁ ho₀ ho₁ n t p

theorem countLaw (ν₀ ν₁ : Measure ℝ) [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (n j : ℕ) (hj : j ≤ n) :
    (Cut.productLaw n ν₀ ν₁).map (Cut.T (Cut.coord n) j) =
      (Measure.pi (fun i : Fin n => if i.val < j then shiftOneLaw ν₁ else ν₀)).map
        (fun x => ∑ i : Fin n, x i) :=
  commonCountPosition_law ν₀ ν₁ n j hj

end Zolotarev.Bridge
