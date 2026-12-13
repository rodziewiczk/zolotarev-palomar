module

public import Proof.SpanBands

@[expose] public section

noncomputable section
namespace Zolotarev.Span
open MeasureTheory Set Real BerryEsseen Match Phase Frequency Bridge Seven.Smoothing Large
open scoped Real

variable {P : ProbabilityMeasure ℝ} {n : ℕ} {u b s : ℝ}

def Sufficient (a g : ℝ) : Prop :=
  ∀ L H : ℝ → ℝ, IntegrableOn L (Ioc 0 τ) → IntegrableOn H (Ioc τ 1) →
    (∀ s ∈ Ioo 0 τ, L s ≤ band a g s) → (∀ s ∈ Ioo τ 1, H s ≤ g * high a s) →
    a*((∫ s in Ioc 0 τ, L s) + (∫ s in Ioc τ 1, H s) + g * Large.tail a) ≤ 0.4075

theorem sufficient (hn : 19 ≤ n) (hP : StandardizedLaw P) (hb : 2 ≤ ρ P)
    {g : ℝ} (hg : ratio (ρ P) ≤ g) (ht : Sufficient (parameter n (ρ P)) g) :
    √n * prawitzFourTermBound P n (scale (ρ P)) τ ≤ 0.4075 * ρ P := by
  have hn' : 0 < n := by omega
  have hp := ratio_pos hb
  have h₁ := hP.integrableOn_prawitzTerm1 n (scale_pos hb) split_mem
  have h₂ := integrableOn_prawitzTerm2 P n (scale (ρ P)) split_mem
  have h₃ := integrableOn_prawitzTerm3 n (scale (ρ P)) split_mem
  have hh := ht _ _ ((h₁.add h₃).const_mul (ratio (ρ P))) (h₂.const_mul (ratio (ρ P)))
    (fun s hs => scaled_band hn hP hb hg hs) (by
      intro s hs
      have hx := mod_bound hP hb (show s ∈ Ioc (0:ℝ) 1 from ⟨split_mem.1.trans hs.1,hs.2.le⟩)
      have hd := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx n)
        (norm_nonneg (prawitzKernelK2 s))
      exact mul_le_mul hg (hd.trans (bound_high n (ρ P) hs)) (by positivity) (hp.le.trans hg))
  rw [integral_const_mul,integral_const_mul] at hh
  simp only [Pi.add_apply] at hh
  rw [integral_add h₁ h₃] at hh
  have ha : 0 < n*scale (ρ P)^2*τ^2/2 := by
    have := split_mem.1
    have := scale_pos hb
    positivity
  have he := div_le_div_of_nonneg_right (expIntegralE1_le_sharpened ha)
    (show 0 ≤ 2*π by positivity)
  have he' := (mul_le_mul_of_nonneg_left (he.trans (last_band hn' hb)) hp.le).trans
    (mul_le_mul_of_nonneg_right hg (show 0 ≤ Large.tail (parameter n (ρ P)) by
      unfold Large.tail; positivity))
  have hr : 0 < ρ P := by linarith
  have hl : 0 < parameter n (ρ P) := by unfold parameter; positivity
  have eq : √n = ρ P * parameter n (ρ P) * ratio (ρ P) := by
    unfold parameter ratio
    field_simp
  rw [eq,mul_assoc,mul_assoc,mul_comm (0.4075:ℝ)]
  apply mul_le_mul_of_nonneg_left _ hr.le
  unfold prawitzFourTermBound
  linarith only [hh,mul_le_mul_of_nonneg_left he' hl.le]

def Global : Prop :=
  ∀ a g : ℝ, 0.37 ≤ a → 0 < g → g ≤ 1.4 → 4.35*(g-1) ≤ 0.8*a*g →
    ∃ G, g ≤ G ∧ Sufficient a G

theorem exclude (all : Global) (hn : 19 ≤ n)
    (hc : 0.4075 ≤ CQ n) (hP : StandardizedLaw P)
    {x : ℝ} (ha : Beats P n x) : ρ P < 2 := by
  by_contra! h
  have hr : 0 < ρ P := by linarith
  have hn' : 0 < n := by omega
  have he := (mul_le_mul_of_nonneg_right hc hr.le).trans_lt
    (show CQ n * ρ P < Central.score P n x from ha)
  have hg : 0 ≤ gaussianCDF x := measureReal_nonneg
  have hx : closedCDF (normalizedSumLaw P n) x ≤ 1 := by
    unfold closedCDF
    exact (measureReal_mono (subset_univ _)).trans (by simp)
  have ht : 4.35 ≤ √n := Real.le_sqrt_of_sq_le (by
    linarith only [show (19:ℝ) ≤ n by exact_mod_cast hn])
  have hl : 0.37 ≤ parameter n (ρ P) := by
    rw [parameter,le_div_iff₀ (by positivity)]
    unfold Central.score at he
    linarith [mul_le_mul_of_nonneg_left ((sub_le_self _ hg).trans hx) (sqrt_nonneg (n:ℝ))]
  have hl' : 4.35*(ratio (ρ P)-1) ≤ 0.8*parameter n (ρ P)*ratio (ρ P) := by
    unfold ratio parameter
    field_simp
    linarith
  obtain ⟨G,hG,hg'⟩ := all _ _ hl (ratio_pos h) (ratio_cap h) hl'
  have hu := sufficient hn hP h hG hg'
  have hd := closedCDF_sub_gaussianCDF_le_prawitzFourTermBound_of_beurling
    closedCDF_le_beurling_limit hP hn' (scale_pos h) split_mem x
  exact he.not_ge ((mul_le_mul_of_nonneg_left hd (sqrt_nonneg _)).trans hu)

end Zolotarev.Span
