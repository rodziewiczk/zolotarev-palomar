module

public import Proof.Zolotarev.OneReplace

@[expose] public section

/-! The independently randomized mixed column. -/

noncomputable section
namespace Zolotarev.Cut

open Real Set MeasureTheory ProbabilityTheory

variable {F : ℝ → ℝ} {r v m u R S : ℝ} {Ω : Type*}
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a b : Ω → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

variable {n : ℕ} {U : Columns n Ω} {s₀ s₁ η γ t : ℝ} {k : ℕ}
  {ν₀ ν₁ : Measure ℝ} [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]

variable {w c₀ c₁ : ℝ} {b₀ b₁ : Ω → ℝ}

lemma avg_nonneg {x y : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ avg γ x y := add_nonneg (mul_nonneg (sub_nonneg.mpr hγ.2) hx) (mul_nonneg hγ.1 hy)

lemma avg_paid {x y : ℝ} (hγ : γ ∈ Icc (0:ℝ) 1) (hm : 0 < m) (c₀ c₁ : ℝ) :
    paid m (avg γ x y) (avg γ c₀ c₁) ≤ avg γ (paid m x c₀) (paid m y c₁) := by
  have hh : (avg γ x y)^2 ≤ avg γ (x^2) (y^2) := by
    unfold avg
    linear_combination mul_nonneg (mul_nonneg hγ.1 (sub_nonneg.mpr hγ.2)) (sq_nonneg (x-y))
  have he := div_le_div_of_nonneg_right hh (show 0 ≤ 5*m by positivity)
  unfold paid avg at *
  linear_combination he

theorem Recovery.replace_pair (h : Recovery F r v m R S)
    (ha : Measurable a) (hi : MemLp a 2 μ) (hc : (∫ ω, a ω ∂μ)=0)
    (hs : (∫ ω, a ω^2 ∂μ)+(w-v) ≤ S)
    (h₀ : Price ν₀ c₀) (h₁ : Price ν₁ c₁)
    (hl : MeasurePreserving b₀ μ ν₀) (hu : MeasurePreserving b₁ μ ν₁)
    (hl' : IndepFun a b₀ μ) (hu' : IndepFun a b₁ μ)
    (hw : v ≤ w) (hγ : γ ∈ Icc (0:ℝ) 1) :
    avg γ (revenue F r v w μ (fun ω => a ω+b₀ ω)) (revenue F r v w μ (fun ω => a ω+b₁ ω)) ≤
      revenue F r v (w+avg γ (second ν₀) (second ν₁)) μ a +
      avg γ (paid m (second ν₀) c₀) (paid m (second ν₁) c₁) := by
  have he := avg_le hγ (h.add_noise ha hi hc hs h₀ hl hl' hw)
    (h.add_noise ha hi hc hs h₁ hu hu' hw)
  have hn : 0 ≤ avg γ (second ν₀) (second ν₁) :=
    avg_nonneg hγ (integral_nonneg (fun _ => sq_nonneg _)) (integral_nonneg (fun _ => sq_nonneg _))
  have hj := h.add_variance hi hw hn
  have hk := avg_paid (x := second ν₀) (y := second ν₁) hγ h.positive c₀ c₁
  refine he.trans (le_trans ?_ (add_le_add_right hk _))
  unfold paid
  unfold avg vcharge at hj ⊢
  linear_combination hj

end Zolotarev.Cut
