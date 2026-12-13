module

public import Proof.Zolotarev.BinaryScale

@[expose] public section

/-!
Expected cost of Gaussian replacement on both rays, including the
separately priced overshoot. This step uses no support bounds other
than the two half-lines defining the cut.
-/

noncomputable section
namespace Zolotarev.Cut.Rates

open MeasureTheory Set

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s : Rates} {p y K τ n N C z a b u ρ H : ℝ}


def expectedCost (s : Rates) (μ ν : Measure ℝ) (p : ℝ) :=
  (1-p)*(s.X₀*cube μ+s.d₀*second μ) +
  p*(s.Z₁*above ν+s.X₁*below ν+s.d₁*second ν)

def balance (s : Rates) (μ ν : Measure ℝ) (p y : ℝ) :=
  (1-p)*second μ*s.q₀ p y+p*second ν*s.q₁ p y

def stairCost (s : Rates) (ν : Measure ℝ) (p y K : ℝ) :=
  p*(1-p)*K*∫ u, staircase (clipped (s.l-y)) u ∂ν

structure Admissible (s : Rates) : Prop extends s.Shape where
  positive : 0 < s.A
  zeroRate : s.X₀ ∈ Icc 0 s.A
  oneRate : s.X₁ ∈ Icc 0 s.A
  upperRate : 0 ≤ s.Z₁
  zeroFee : 0 ≤ s.d₀
  oneFee : 0 ≤ s.d₁

lemma expected_lower (h : s.Admissible) (hμ : Noise μ)
    (hy : y ≤ p) (h₀ : ∀ᵐ u ∂μ, u ≤ p-y) :
    (∫ u, s.cost₀ u ∂μ) + s.q₀ p y*second μ ≤ ∫ u, s.budget p (-u) ∂μ := by
  have hh := integral_mono_ae ((hμ.int_cost₀ s).add (hμ.int_sq.const_mul (s.q₀ p y)))
    (hμ.int_budget s p).2 (h₀.mono fun _ hu => lower_ray h.positive.le h.zeroRate hy hu)
  simp only [Pi.add_apply] at hh
  rw [integral_add (hμ.int_cost₀ s) (hμ.int_sq.const_mul _),integral_const_mul] at hh
  exact hh

lemma expected_upper (h : s.Admissible) (hν : Noise ν) (hy : y < s.l)
    (h₁ : ∀ᵐ u ∂ν, p-y ≤ 1+u) (hK : (1-p)*K ≤ s.J) :
    (∫ u, s.cost₁ u ∂ν) + (1-p)*K*(∫ u, staircase (clipped (s.l-y)) u ∂ν) +
      s.q₁ p y*second ν ≤ ∫ u, s.budget (1-p) u ∂ν := by
  have hx : 0 < clipped (s.l-y) := lt_min (sub_pos.mpr hy) (by norm_num)
  have he := (integrable_staircase hx hν.int_sq).const_mul ((1-p)*K)
  have hi : Integrable (fun u => s.cost₁ u+(1-p)*K*staircase (clipped (s.l-y)) u) ν :=
    (hν.int_cost₁ s).add he
  have hh := integral_mono_ae (hi.add (hν.int_sq.const_mul (s.q₁ p y)))
    (hν.int_budget s (1-p)).1 (h₁.mono fun _ hu => upper_ray h.toShape h.oneRate hy
      (sub_le_iff_le_add'.mpr hu) hK)
  simp only [Pi.add_apply] at hh
  rw [integral_add hi (hν.int_sq.const_mul _),integral_add (hν.int_cost₁ s) he,
    integral_const_mul,integral_const_mul] at hh
  exact hh

theorem pays_cost (h : s.Admissible) (hμ : Noise μ) (hν : Noise ν)
    (hp : p ∈ Icc (0:ℝ) 1) (hl : s.l ≤ p) (hy : y < s.l)
    (h₀ : ∀ᵐ u ∂μ, u ≤ p-y) (h₁ : ∀ᵐ u ∂ν, p-y ≤ 1+u) (hK : (1-p)*K ≤ s.J) :
    s.expectedCost μ ν p + s.stairCost ν p y K + s.balance μ ν p y ≤
      s.expectedBudget μ ν p := by
  have hi := expected_lower h hμ (hy.le.trans hl) h₀
  have hj := expected_upper h hν hy h₁ hK
  rw [hμ.mean_cost₀] at hi
  rw [hν.mean_cost₁] at hj
  unfold expectedCost stairCost balance expectedBudget
  linear_combination mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hp.2)
    + mul_le_mul_of_nonneg_left hj hp.1

lemma expectedCost_nonneg (h : s.Admissible) (μ ν : Measure ℝ) (hp : p ∈ Icc (0:ℝ) 1) :
    0 ≤ s.expectedCost μ ν p := by
  have h₀ : 0 ≤ cube μ := integral_nonneg (fun _ => by positivity)
  have h₁ : 0 ≤ above ν := integral_nonneg (fun _ => pow_nonneg (Match.up_nonneg _) _)
  have h₂ : 0 ≤ below ν := integral_nonneg (fun _ => pow_nonneg (Match.down_nonneg _) _)
  have h₃ : 0 ≤ second μ := integral_nonneg (fun _ => sq_nonneg _)
  have h₄ : 0 ≤ second ν := integral_nonneg (fun _ => sq_nonneg _)
  have h₅ := h.zeroRate.1
  have h₆ := h.oneRate.1
  have h₇ := h.upperRate
  have h₈ := h.zeroFee
  have h₉ := h.oneFee
  have h₁₀ := hp.1
  have h₁₁ := sub_nonneg.mpr hp.2
  unfold expectedCost
  positivity

end Zolotarev.Cut.Rates
