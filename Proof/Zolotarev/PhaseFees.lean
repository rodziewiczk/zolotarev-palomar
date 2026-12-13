module

public import Proof.Zolotarev.Cutoffs

@[expose] public section

/-!
Uniform constants on the free rectangles and a lower bound for the
phase correction with outward rounding.
-/

noncomputable section
namespace Zolotarev.Phase

open MeasureTheory Match Frequency
open scoped Real

def Mmax (n : ℕ) := (n:ℝ)/4 + 0.585^2
def bUpper (n : ℕ) := π^3/6 + π*0.74*Real.sqrt (Mmax n) / n
def cLower (n : ℕ) := n*Real.sqrt n / (8*π^2 * budget (Mmax n) (-0.585))

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (hm : Standard μ)

include hm in
theorem fee_bounds {n : ℕ} (hn : 0 < n) {H : ℝ} (hz : H*r μ ∈ Set.Icc (-0.585:ℝ) 0.045) :
    bFee μ n H 0.74 ≤ bUpper n ∧ cLower n ≤ cFee μ n H := by
  let z := H*r μ
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hr := hm.r_pos
  have ht := radius_le hm
  have hv : r μ ^ 2 ≤ 1/4 := by nlinarith
  have hz' : z^2 ≤ 0.585^2 := sq_le_sq.mpr
    (by rw [abs_of_pos (by norm_num : (0:ℝ) < 0.585)]
        exact abs_le.mpr ⟨hz.1,by unfold z; linarith [hz.2]⟩)
  have he : z^2 + z/4 ≤ 0.585^2 - 0.585/4 := by
    unfold z
    nlinarith [hz.1,hz.2]
  have hM : 0 < M μ n H := by unfold M; positivity
  have hB := budget_pos (z := z) hM
    (show z^2 ≤ M μ n H from le_add_of_nonneg_left (by positivity))
  have hu : M μ n H ≤ Mmax n := by
    unfold z at hz'
    unfold M Mmax
    linarith [mul_le_mul_of_nonneg_left hv hn'.le]
  have hu' := Real.sqrt_le_sqrt hu
  have hb : budget (M μ n H) z ≤ budget (Mmax n) (-0.585) := by
    unfold budget
    generalize Real.sqrt (M μ n H) = v at hu' ⊢
    generalize Real.sqrt (Mmax n) = w at hu' ⊢
    unfold M Mmax z at *
    linarith [mul_le_mul_of_nonneg_left hv hn'.le]
  constructor
  · apply add_le_add
    · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (by nlinarith [Real.pi_pos] : 2*π*r μ ≤ π) 3) (by norm_num)
    · apply div_le_div_of_nonneg_right _ hn'.le
      exact mul_le_mul (by nlinarith [Real.pi_pos]) hu' (by positivity) (by positivity)
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hb (by positivity))

theorem correction {a b C x x₀ y A B K Y : ℝ}
    (hx : x₀ ≤ x) (h₀ : 0 ≤ x₀) (ha : 0 ≤ a) (hb : 0 < b) (hC : 0 < C)
    (hu : a ≤ A) (hv : B ≤ b) (hw : C ≤ K) (hy : y ≤ Y) :
    a*x₀ + price a b C (max (y-b*x₀) 0) ≤ A*x + K*(max (Y-B*x) 0)^2 := by
  have hp := h₀.trans hx
  refine (minimize hx ha hb hC).trans (add_le_add (mul_le_mul_of_nonneg_right hu hp) ?_)
  have hh := max_le_max (sub_le_sub hy (mul_le_mul_of_nonneg_right hv hp)) (le_refl 0)
  exact mul_le_mul hw (pow_le_pow_left₀ (le_max_right _ _) hh 2)
    (sq_nonneg _) (hC.le.trans hw)

include hm in
theorem scale_correction {n : ℕ} (hn : 0 < n) {H : ℝ}
    (hz : H*r μ ∈ Set.Icc (-0.585:ℝ) 0.045)
    {a b C A y x₀ : ℝ} (hx : x₀ ≤ n * excess μ) (h₀ : 0 ≤ x₀)
    (ha : 0 ≤ a) (hb : 0 < b) (hC : 0 < C)
    (hu : a ≤ A) (hv : bUpper n ≤ b) (hw : C ≤ cLower n)
    (hy : y ≤ 2*|Real.sin (π*(n*p μ+H*r μ))|) :
    a*x₀ + price a b C (max (y-b*x₀) 0) ≤ A*(n*excess μ) +
      n * Real.sqrt n * ((∫ x, majorant ((H-S x) / costScale μ 0.74) ∂iid μ n) -
        (iid μ n).real {x | S x ≤ H}) := by
  obtain ⟨hu',hv'⟩ := fee_bounds hm hn hz
  have hh := correction hx h₀ ha hb hC hu (hu'.trans hv) (hw.trans hv') hy
  rw [← mul_assoc (bFee μ n H 0.74)] at hh
  exact hh.trans (add_le_add_right (phase_price hm hn H (by norm_num : 0 ≤ (0.74:ℝ))) _)

end Zolotarev.Phase
