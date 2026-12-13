module

public import Proof.ArcSignal
public import Proof.ShortConsequences
public import Proof.SevenActualSignal

@[expose] public section

/-! Interpretation of the finite mixtures at the actual binary law. -/

noncomputable section
namespace Zolotarev.Arc

open MeasureTheory Set Real BerryEsseen Seven.Direct Seven.Comparison
open Seven.Direct.Grid

variable {s x : ℝ} {a k : ℕ}


open Match Phase Band
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {H : ℝ}

variable (m : Model) (k : ℕ)

theorem score_eq (hn : m.n = sampleSize k) (hm : Standard μ) (H : ℝ) (s : ℝ) :
    Short.term m.n μ H (F μ) s = signal m (p μ) (position m μ H) s := by
  rw [← matched_signal m k hn hm,amp,Fourier.amplitude,hn]
  have hr := hm.r_pos
  rw [show 2*π/period μ = 2*π*r μ by unfold period; field_simp,
    show 2*π*r μ*s = y s*r μ by unfold y; ring]
  rfl

theorem level_short (hn : m.n = sampleSize k) (hm : Standard μ) (H : ℝ) :
    level m false (p μ) (position m μ H) = 1/2+∫ s, Short.term m.n μ H (F μ) s ∂lower := by
  rw [level_eq,lower,lowInterval,integral_Ico_eq_integral_Ioo]
  simp_rw [score_eq m k hn hm]
  rfl

theorem level_long (hm : Standard μ) (H : ℝ) :
    level model4 true (p μ) (position model4 μ H) =
      1/2 + integralScore lower Band.upper (Fourier.k μ H) (F μ) := by
  rw [level_eq]
  simp_rw [← score_eq model4 1 rfl hm]
  change 1/2 + (∫ s in Ioo (0:ℝ) 1, Short.term 4 μ H (F μ) s) = _
  rw [Fourier.split_band (Short.term_F hm 4 H)]
  rfl

def tail (n : ℕ) (μ : Measure ℝ) (H : ℝ) :=
  ∫ s, ‖Fourier.k μ H s‖*‖F μ s‖^n ∂Band.upper

theorem major_eq (hm : Standard μ) (H : ℝ) :
    Short.major μ H = 8*(level model4 false (p μ) (position model4 μ H) +
      tail 4 μ H - gaussianCDF (H/2))-4*0.39508*B μ := by
  have hi := Short.upper_int (f := fun s => ‖F μ s‖^4)
    (by have := Short.continuous_F hm; fun_prop) μ H
  have hj := (Short.data_four hm H 0).highF
  rw [Short.major,U,Band.V,integralGap,level_short model4 1 rfl hm]
  unfold Band.gap
  rw [integral_sub hi hj]
  unfold integralScore tail
  change 8*(1/2+((∫ s, Short.term 4 μ H (F μ) s ∂lower)+
    (∫ s, Short.term 4 μ H (F μ) s ∂Band.upper))-gaussianCDF (H/2))-4*0.39508*B μ+
    8*((∫ s, ‖Fourier.k μ H s‖*‖F μ s‖^4 ∂Band.upper)-
    (∫ s, Short.term 4 μ H (F μ) s ∂Band.upper)) = _
  rw [show model4.n=4 from rfl]
  ring

end Zolotarev.Arc
