module

public import Proof.UniformPrices
public import Proof.SpanExclusion

@[expose] public section

/-! Two estimates suffice, with the same radial majorant in both.
An upper bound for the allowance of the binary law gives a quantitative
bound on the excess third moment of a putative counterexample. -/
noncomputable section
namespace Zolotarev.Uniform
open MeasureTheory Set Real BerryEsseen Match Phase Frequency Seven.Comparison Seven.Tariff

variable {d n k : ℕ} {D a s t u : ℝ}

open Bridge Zolotarev.Small

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {H c fee lam : ℝ} {tight : Bool}

lemma fee_le (hm : Standard μ) (ha : Above d c μ H) (hc : 0.4075 ≤ c)
    (hv : Valid μ lam) (hz : zone μ (costScale μ lam) tight)
    (h : ∀ D ∈ Icc 2 (costScale μ lam), ∀ z ∈ Icc 2 D,
      V d D tight + lam*G d z ≤ 0.4075-fee) :
    fee*excess μ ≤ room d c μ H := by
  have hh := priced_at d hm H hv le_rfl hz h
  have hd := scale_pos hm hv.lam_nn
  have he := Fourier.majorization hm (sampleSize d) H hd
  unfold sampleIntegral at hh
  have hf := mul_le_mul_of_nonneg_right hc hm.excess_nonneg
  unfold Above at ha
  unfold room
  unfold excess at hh hf ⊢
  linarith only [hh,ha,hf,mul_le_mul_of_nonneg_left he (sqrt_nonneg (sampleSize d:ℝ))]


lemma broad (hn : 19 ≤ sampleSize d) (hm : Standard μ) (ha : Above d c μ H)
    (hc : 0.4075 ≤ c) (hr : ρ μ ≤ 2) :
    0.028*excess μ ≤ room d c μ H := by
  have hr' : ρ μ ≤ 2.13 := by linarith
  have hp := Seven.wide_range hm hr'
  have hv := (first_scale hm ⟨by linarith [hp.1],by linarith [hp.2]⟩ hr').1
  have hd : costScale μ 0.94 ≤ 3 := by
    have hh := hm.excess_nonneg
    unfold costScale excess at *
    linarith [binary_period hm,radius_le hm]
  apply fee_le hm ha hc hv (zone_start hm hr')
  intro D hD z hz
  have hi := hD.2.trans hd
  linarith only [(wide_price hn ⟨hD.1,hi⟩).1,(wide_price hn ⟨hz.1,hz.2.trans hi⟩).2]

lemma precise (hn : 19 ≤ sampleSize d) (hm : Standard μ) (ha : Above d c μ H)
    (hc : 0.4075 ≤ c) (hp : p μ ∈ Icc (0.34:ℝ) 0.48) (he : excess μ ≤ 0.06) :
    0.124*excess μ ≤ room d c μ H := by
  have h₀ := (free_region hm hp).2.1
  obtain ⟨hv,hd⟩ := final_scale hm hp he
  have hz : zone μ (costScale μ 0.74) false := by
    simp only [zone,costScale,Bool.false_eq_true,ite_false]
    constructor <;> linarith [hm.excess_nonneg,two_period hm]
  apply fee_le hm ha hc hv hz
  intro D hD z hz'
  have hi : D ≤ 2.24 := by linarith only [hD.2,hd,h₀]
  linarith only [(core_price hn ⟨hD.1,hi⟩).1,(core_price hn ⟨hz'.1,hz'.2.trans hi⟩).2]

theorem budget (hn : 19 ≤ sampleSize d) (hm : Standard μ) (ha : Above d c μ H)
    (hc : 0.4075 ≤ c) (hr : ρ μ ≤ 2) (hp : p μ ∈ Icc (0.34:ℝ) 0.48)
    (hu : sampleSize d * room d c μ H ≤ 0.023) :
    sampleSize d * excess μ ≤ 0.186 := by
  have hn' : (19:ℝ) ≤ sampleSize d := by exact_mod_cast hn
  have hh := broad hn hm ha hc hr
  have he : excess μ ≤ 0.06 := by
    linarith only [hu,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (sampleSize d)),
      mul_le_mul_of_nonneg_right hn' hm.excess_nonneg]
  have hi := precise hn hm ha hc hp he
  linarith only [hu,mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) (sampleSize d))]

theorem reduce {P : ProbabilityMeasure ℝ} {x : ℝ}
    (hn : 19 ≤ sampleSize d) (hc : 0.4075 ≤ CQ (sampleSize d)) (hP : StandardizedLaw P)
    (ha : Beats P (sampleSize d) x) :
    ρ P < 2 ∧ 0.028*excess P ≤ room d (CQ (sampleSize d)) P (x*√(sampleSize d)) := by
  have hr := Span.third_moment hn hc hP ha
  exact ⟨hr,broad hn (standard_iff.mp hP) (above_raw hP le_rfl ha) hc hr.le⟩

end Zolotarev.Uniform
