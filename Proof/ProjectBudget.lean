module

public import Proof.ProjectRange

@[expose] public section

/-! A quadratic joint constraint on the signed variance split and the
excess third moment of a competitor. -/
noncomputable section
namespace Zolotarev.Projection
open MeasureTheory Set Real BerryEsseen Match Phase Frequency Seven.Comparison Seven.Tariff
open Bridge Zolotarev.Small
open Zolotarev.Uniform (target target_floor target_le)
variable {d n : ℕ} {P : ProbabilityMeasure ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {x H c : ℝ}

def Near (μ : Measure ℝ) (H : ℝ) : Prop :=
  p μ ∈ Icc (0.376:ℝ) 0.46 ∧ H*r μ ∈ Icc (-(2/3):ℝ) 0 ∧
  excess μ + 10*(p μ-0.419)^2 ≤ 0.016

lemma improve (hn : 19 ≤ sampleSize d) (hm : Standard μ) (ha : Above d c μ H)
    (hc : 0.4075 ≤ c) (hr : ρ μ ≤ 2) (hp : p μ ∈ Icc (0.34:ℝ) 0.48)
    (he : excess μ ≤ 0.071) :
    0.07*excess μ ≤ room d c μ H := by
  have hr' : ρ μ ≤ 2.13 := by linarith
  have h₀ := (free_region hm hp).2.1
  have hv := (first_scale hm ⟨by linarith [hp.1],by linarith [hp.2]⟩ hr').1
  have hd : costScale μ 0.94 ≤ 2.24 := by
    unfold costScale
    linarith only [h₀,he]
  apply Zolotarev.Uniform.fee_le hm ha hc hv (zone_start hm hr')
  intro D hD z hz
  have hi := hD.2.trans hd
  linarith only [(Zolotarev.Uniform.core_price hn ⟨hD.1,hi⟩).1,
    (Zolotarev.Uniform.core_price hn ⟨hz.1,hz.2.trans hi⟩).2]

theorem near (hn : 19 ≤ sampleSize d) (h : Bound (sampleSize d))
    (hP : StandardizedLaw P) (hx : Beats P (sampleSize d) x) :
    Near P (x*√(sampleSize d)) := by
  have hm := standard_iff.mp hP
  have hl := target_le hn
  have hc := target_floor hn
  have ha := above_raw hP hl hx
  have hr := Span.third_moment hn (hc.trans hl) hP hx
  have hs := Zolotarev.Uniform.broad hn hm ha hc hr.le
  have he := hx.excess_pos hP
  have hb : B P < 2 := by unfold excess at he;linarith
  have hh : p P ∈ Ioo (0:ℝ) 1 := ⟨hm.p_pos,by linarith [hm.q_pos,hm.p_add_q]⟩
  have ht := locate hn h hh (Zolotarev.Uniform.variance_min hm hb)
    (z := x*√(sampleSize d)*r P)
  rw [Zolotarev.Uniform.surplus_eq hm] at ht
  have hn' : (19:ℝ) ≤ sampleSize d := by exact_mod_cast hn
  obtain ⟨hp,hz,hu⟩ := ht (mul_pos (by linarith) ((mul_pos (by norm_num) he).trans_le hs))
  have hk : p P ∈ Icc (0.34:ℝ) 0.48 := ⟨by linarith [hp.1],by linarith [hp.2]⟩
  have hi : 1.205*room d (target (sampleSize d)) P (x*√(sampleSize d)) ≤
      0.149*budget (p P) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < sampleSize d by linarith)
    linarith only [hu]
  unfold budget at hi
  have he' : excess P ≤ 0.071 := by linarith only [hi,hs,sq_nonneg (p P-0.419)]
  have hs' := improve hn hm ha hc hr.le hk he'
  have hf : excess P ≤ 0.06 := by linarith only [hi,hs',sq_nonneg (p P-0.419)]
  have hs'' := Zolotarev.Uniform.precise hn hm ha hc hk hf
  exact ⟨hp,hz,by linarith only [hi,hs'',he,sq_nonneg (p P-0.419)]⟩

end Zolotarev.Projection
