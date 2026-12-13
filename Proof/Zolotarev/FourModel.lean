module

public import Proof.Zolotarev.FourBand

@[expose] public section

/-!
The four-observation reduction on its exact subintervals for a
standardized law. Kernel integrability, the one-sided majorization
and the two numerical price tests are explicit hypotheses.
-/

noncomputable section
namespace Zolotarev.Band

open MeasureTheory Match Frequency
open scoped Real

def lowInterval := Set.Ico (0:ℝ) (2/3)
def highInterval := Set.Icc (2/3:ℝ) 1

def lower : Measure ℝ := volume.restrict lowInterval
def upper : Measure ℝ := volume.restrict highInterval

def y (s : ℝ) := 2*π*s
def F (μ : Measure ℝ) (s : ℝ) := charFun (binary μ) (y s * r μ)
def G (μ : Measure ℝ) (s : ℝ) := charFun μ (y s * r μ)
def T (μ : Measure ℝ) (s : ℝ) := (y s * r μ)^3/6
def L (μ : Measure ℝ) (s : ℝ) :=
  2*0.74*r μ^3*(2-2*Real.cos (y s)-y s*Real.sin (y s))

def V (μ : Measure ℝ) (K : ℝ → ℂ) (c Φ : ℝ) :=
  8*(1/2+integralScore lower upper K (F μ)-Φ)-4*c*B μ

def U (μ : Measure ℝ) (K : ℝ → ℂ) (c Φ : ℝ) :=
  V μ K c Φ + integralGap upper K (F μ)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (hm : Standard μ)

include hm in
theorem estimates_four (hp : p μ ∈ Set.Icc (0.324:ℝ) 0.49) (hd : excess μ ≤ 0.11) :
    Estimates lower upper (F μ) (G μ) (T μ) (L μ) (excess μ) := by
  have hr := hm.r_pos
  have hh (s : ℝ) (hs : 0 ≤ s) : ‖G μ s-F μ s‖ ≤ excess μ*T μ s := by
    have hc := hm.charFun_bound (y s*r μ)
    rw [abs_of_nonneg (show 0 ≤ y s*r μ by unfold y; positivity)] at hc
    exact hc.trans (le_of_eq (by unfold T; ring))
  constructor
  · unfold lower lowInterval
    filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
    have hx : 0 ≤ s := hs.1
    exact ⟨by unfold T y; positivity,hh s hx⟩
  · unfold upper highInterval
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hy : y s ∈ Set.Icc (4*π/3) (2*π) := by
      unfold y
      constructor <;> nlinarith [hs.1,hs.2,Real.pi_pos]
    have hs' : 0 ≤ s := by linarith [hs.1]
    have h₀ : 0 ≤ y s := by unfold y; positivity
    have h₁ := sine_sign (x := y s) ⟨by linarith [hy.1,Real.pi_pos],hy.2⟩
    refine ⟨?_,hh s hs',high_four hm hp hd hy⟩
    exact mul_nonneg (by positivity) (sub_nonneg.mpr
      (le_trans (mul_nonpos_of_nonneg_of_nonpos h₀ h₁)
        (by linarith [Real.cos_le_one (y s)])))

include hm in
theorem four_model {K : ℝ → ℂ} {a b c d Φ H : ℝ}
    (hp : p μ ∈ Set.Icc (0.324:ℝ) 0.49) (h₀ : excess μ ≤ 0.11)
    (hi : Integrals lower upper K (F μ) (G μ) (T μ) (L μ) d)
    (hd : excess μ ≤ d)
    (hbad : c*ρ μ ≤ 2*((Phase.iid μ 4).real {x | Phase.S x ≤ H} - Φ))
    (hmain : (Phase.iid μ 4).real {x | Phase.S x ≤ H} ≤
      1/2 + integralScore lower upper K (G μ))
    (ha : a ≤ margin lower upper K (F μ) (T μ) (L μ) c d)
    (hb : 0 ≤ b) (hcap : cap upper K (F μ) (T μ) (L μ) d ≤ b^2) :
    a*(4*excess μ) +
      (max (Real.sqrt (U μ K c Φ - V μ K c Φ) - b*(4*excess μ)) 0)^2 ≤ U μ K c Φ := by
  refine four_band (V₀ := 8*(1/2-Φ)-4*c*B μ) hi (estimates_four hm hp h₀)
    hm.excess_nonneg hd ?_ ?_ rfl ha hb hcap
  · unfold excess
    linarith
  · unfold V
    ring

end Zolotarev.Band
