module

public import Proof.ArcFineRows
public import Proof.ShortConsequences

@[expose] public section

noncomputable section
namespace Zolotarev.Short.Grid

open MeasureTheory Match Frequency Band Set Real BerryEsseen
open Seven.FP Seven.Tariff Seven.Comparison

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {H s x a b : ℝ} {i j v w k N d : ℕ}


set_option maxHeartbeats 800000 in
theorem price_fine (hm : Standard μ) (H : ℝ) (hp : p μ ∈ Icc (0.355:ℝ) 0.365) :
    0.143 ≤ Band.margin lower upper (Fourier.k μ H) (F μ) (T μ) (L μ) 0.39508 0.01 ∧
    Band.cap upper (Fourier.k μ H) (F μ) (T μ) (L μ) 0.01 ≤ (0.97:ℝ)^2 := by
  obtain ⟨hl,hu⟩ := indices hm hp (by norm_num)
  have l0 : Dn (r μ ^ 2) 2289750000 := by norm_num [Dn,val,M]; linarith only [hl]
  rcases le_total (r μ ^ 2) (val 2298750000) with h|l1
  · simpa only [show val 100000000 = 0.01 by norm_num [val,M],
      show (↑(14300:ℕ):ℝ)/100000 = 0.143 by norm_num,
      show (↑(970:ℕ):ℝ)/1000 = 0.97 by norm_num] using
      four hm H fine0 l0 ⟨sq_nonneg _,h⟩ (by decide)
  rcases le_total (r μ ^ 2) (val 2308750000) with h|l2
  · simpa only [show val 100000000 = 0.01 by norm_num [val,M],
      show (↑(14300:ℕ):ℝ)/100000 = 0.143 by norm_num,
      show (↑(970:ℕ):ℝ)/1000 = 0.97 by norm_num] using
      four hm H fine1 l1 ⟨sq_nonneg _,h⟩ (by decide)
  have h : r μ ^ 2 ≤ val 2317750000 := by norm_num [val,M]; linarith only [hu]
  simpa only [show val 100000000 = 0.01 by norm_num [val,M],
    show (↑(14300:ℕ):ℝ)/100000 = 0.143 by norm_num,
    show (↑(970:ℕ):ℝ)/1000 = 0.97 by norm_num] using
    four hm H fine2 l2 ⟨sq_nonneg _,h⟩ (by decide)

end Zolotarev.Short.Grid
