module

public import Proof.SevenHighRate

@[expose] public section

/-!
The moving reference has a scalar upper derivative bound. A single
mean-value argument now handles the five rates at their actual scales.
-/

noncomputable section
namespace Zolotarev.Seven.Comparison

open MeasureTheory Match Phase Frequency Set Real BerryEsseen

variable (k : ℕ)
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {D H t lam s : ℝ}

open Filter
open scoped Topology

def G (z : ℝ) := √(sampleSize k)*(rateA k z + J k z/z)

def speed (μ : Measure ℝ) (H D : ℝ) := (∫ s in half, rawSlope k μ H D s) + rateA k D

lemma ref_deriv (hm : Standard μ) (H : ℝ) (hd : 2 ≤ D) :
    HasDerivAt (refAt k μ H) (speed k μ H D) D := by
  have hh := (differentiate k hm H (show 1 < D by linarith)).2
  exact (hh.const_add (1/2:ℝ)).add (rateA_deriv k (show 1.95 < D by linarith)).2

lemma speed_bound (hm : Standard μ) (H : ℝ) (hd : period μ ≤ D) :
    √(sampleSize k)*speed k μ H D ≤ G k D := by
  have hp : 0 < D := by linarith [two_period hm]
  unfold speed G
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  rw [add_comm]
  exact add_le_add le_rfl ((le_div_iff₀ hp).mpr (by rw [mul_comm]; exact slope_cost k hm H hd))

theorem move_ref (hm : Standard μ) (H : ℝ) (hd : period μ ≤ D) :
    ∃ z ∈ Icc (period μ) D,
      √(sampleSize k)*(refAt k μ H D - reference k μ H) ≤ (D-period μ)*G k z := by
  rcases hd.eq_or_lt with he|he
  · exact ⟨D,⟨he.le,le_rfl⟩,by simp [reference,he]⟩
  have hc : ContinuousOn (refAt k μ H) (Icc (period μ) D) :=
    fun z hz => (ref_deriv k hm H ((two_period hm).trans hz.1)).continuousAt.continuousWithinAt
  obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope (refAt k μ H) (speed k μ H) he hc
    (fun z hz => ref_deriv k hm H ((two_period hm).trans hz.1.le))
  refine ⟨z,⟨hz.1.le,hz.2.le⟩,?_⟩
  have hh := speed_bound k hm H hz.1.le
  rw [hz',← mul_div_assoc,div_le_iff₀ (sub_pos.mpr he),mul_comm (G k z)] at hh
  exact hh


theorem priced_at (hm : Standard μ) (H : ℝ) {D₀ bound : ℝ} {tight : Bool}
    (hv : Valid μ lam) (hd : costScale μ lam ≤ D₀)
    (hz : zone μ (costScale μ lam) tight)
    (hc : ∀ D ∈ Icc 2 D₀, ∀ z ∈ Icc 2 D, V k D tight + lam*G k z ≤ bound) :
    √(sampleSize k)*(sampleIntegral k μ H (costScale μ lam) - reference k μ H) ≤
      bound * excess μ := by
  have h₁ := compare_at k hm hv hz H
  obtain ⟨z,hz',h₂⟩ := move_ref k hm H hz.1
  have hh := hc _ ⟨(two_period hm).trans hz.1,hd⟩ _
    ⟨(two_period hm).trans hz'.1,hz'.2⟩
  rw [show costScale μ lam - period μ = lam*excess μ by unfold costScale; ring] at h₂
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hh hm.excess_nonneg]

def Price (D₀ lam fee : ℝ) (tight : Bool) : Prop :=
  ∀ D ∈ Icc 2 D₀, ∀ z ∈ Icc 2 D, V 4 D tight + lam*G 4 z ≤ lowConstant-fee

structure Prices : Prop where
  start : Price 3.14 0.94 0.008 false
  step : Price 2.7 0.94 0.016 false
  next : Price 2.4 0.94 0.032 false
  mid : Price 2.23 0.77 0.080 false
  last : Price 2.156 0.74 0.155 true

theorem single_rate (hm : Standard μ) (H : ℝ) {D₀ fee : ℝ} {tight : Bool}
    (hv : Valid μ lam) (hd : costScale μ lam ≤ D₀)
    (hz : zone μ (costScale μ lam) tight) (hc : Price D₀ lam fee tight) :
    FitsRate μ H (reference 4 μ H) lam fee := by
  exact priced_at 4 hm H hv hd hz hc

theorem all_rates (hm : Standard μ) (hc : Prices) (hρ : ρ μ ≤ 2.13) (H : ℝ) :
    RatesAt μ H (reference 4 μ H) :=
  ⟨fun hv hd => single_rate hm H hv hd (zone_start hm hρ) hc.start,
   fun hv hd => single_rate hm H hv hd (zone_start hm hρ) hc.step,
   fun hv hd => single_rate hm H hv hd (zone_start hm hρ) hc.next,
   fun _ he hv hd => single_rate hm H hv hd (zone_mid hm he) hc.mid,
   fun _ he hv hd => single_rate hm H hv hd (zone_last hm he) hc.last⟩

end Zolotarev.Seven.Comparison

namespace Zolotarev.Seven
open MeasureTheory Match Bridge BerryEsseen Comparison

def ReferenceProjection : Prop :=
  ∀ P : ProbabilityMeasure ℝ, StandardizedLaw P → ∀ H : ℝ, Wide P →
    ProjectionData (p P) (-(H*r P)) (surplus P H (reference 4 P H))

theorem seven_of_scalar_prices (hc : Prices) (hp : ReferenceProjection) :
    optimalConstant 7 = CQ 7 := by
  apply seven_of_comparison
  intro P hP H _ hρ hw _
  exact ⟨reference 4 P H,all_rates (standard_iff.mp hP) hc hρ H,hp P hP H hw⟩

end Zolotarev.Seven
