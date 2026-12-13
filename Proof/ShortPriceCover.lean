module

public import Proof.ShortRows0
public import Proof.ShortRows1
public import Proof.ShortRows2
public import Proof.ShortRows3
public import Proof.ShortRows4
public import Proof.ShortRows5
public import Proof.ShortCosts

@[expose] public section

noncomputable section
namespace Zolotarev.Short.Grid

open MeasureTheory Match Frequency Band Set Real BerryEsseen
open Seven.FP Seven.Tariff Seven.Comparison

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {H s x a b : ℝ} {i j v w k N d : ℕ}


lemma indices (hm : Standard μ) {l u : ℝ} (hp : p μ ∈ Icc l u) (hu : u ≤ 1/2) :
    l*(1-l) ≤ r μ ^ 2 ∧ r μ ^ 2 ≤ u*(1-u) := by
  rw [hm.r_sq,show q μ=1-p μ by linarith [hm.p_add_q]]
  constructor <;> nlinarith [hp.1,hp.2]

set_option maxHeartbeats 800000 in
theorem price_three (hm : Standard μ) (H : ℝ) (hp : p μ ∈ Icc (0.326:ℝ) 0.475) :
    0.075 ≤ marginThree μ H := by
  obtain ⟨hl,hu⟩ := indices hm hp (by norm_num)
  have l0 : Dn (r μ ^ 2) 2197000000 := by norm_num [Dn,val,M]; linarith only [hl]
  rcases le_total (r μ ^ 2) (val 2219000000) with h|l1
  · exact three hm H row0_0 l0 ⟨sq_nonneg _,h⟩
  rcases le_total (r μ ^ 2) (val 2239700000) with h|l2
  · exact three hm H row0_1 l1 ⟨sq_nonneg _,h⟩
  rcases le_total (r μ ^ 2) (val 2262800000) with h|l3
  · exact three hm H row0_2 l2 ⟨sq_nonneg _,h⟩
  rcases le_total (r μ ^ 2) (val 2285500000) with h|l4
  · exact three hm H row0_3 l3 ⟨sq_nonneg _,h⟩
  rcases le_total (r μ ^ 2) (val 2308400000) with h|l5
  · exact three hm H row0_4 l4 ⟨sq_nonneg _,h⟩
  rcases le_total (r μ ^ 2) (val 2331900000) with h|l6
  · exact three hm H row0_5 l5 ⟨sq_nonneg _,h⟩
  rcases le_total (r μ ^ 2) (val 2356700000) with h|l7
  · exact three hm H row0_6 l6 ⟨sq_nonneg _,h⟩
  rcases le_total (r μ ^ 2) (val 2383500000) with h|l8
  · exact three hm H row0_7 l7 ⟨sq_nonneg _,h⟩
  rcases le_total (r μ ^ 2) (val 2409500000) with h|l9
  · exact three hm H row0_8 l8 ⟨sq_nonneg _,h⟩
  rcases le_total (r μ ^ 2) (val 2439000000) with h|l10
  · exact three hm H row0_9 l9 ⟨sq_nonneg _,h⟩
  rcases le_total (r μ ^ 2) (val 2473500000) with h|l11
  · exact three hm H row0_10 l10 ⟨sq_nonneg _,h⟩
  have h : r μ ^ 2 ≤ val 2500000000 := by norm_num [val,M]; linarith only [hu]
  exact three hm H row0_11 l11 ⟨sq_nonneg _,h⟩

set_option maxHeartbeats 800000 in
theorem price_outer (hm : Standard μ) (H : ℝ) (hp : p μ ∈ Icc (0.31:ℝ) 0.495) :
    0.085 ≤ Band.margin lower upper (Fourier.k μ H) (F μ) (T μ) (L μ) 0.39508 0.11 ∧
    Band.cap upper (Fourier.k μ H) (F μ) (T μ) (L μ) 0.11 ≤ (1.11:ℝ)^2 := by
  obtain ⟨hl,hu⟩ := indices hm hp (by norm_num)
  have l0 : Dn (r μ ^ 2) 2139000000 := by norm_num [Dn,val,M]; linarith only [hl]
  rcases le_total (r μ ^ 2) (val 2179700000) with h|l1
  · simpa only [show val 1100000000 = 0.11 by norm_num [val,M],
      show (↑(8500:ℕ):ℝ)/100000 = 0.085 by norm_num,
      show (↑(1110:ℕ):ℝ)/1000 = 1.11 by norm_num] using
      four hm H row1_0 l0 ⟨sq_nonneg _,h⟩ (by decide)
  rcases le_total (r μ ^ 2) (val 2225400000) with h|l2
  · simpa only [show val 1100000000 = 0.11 by norm_num [val,M],
      show (↑(8500:ℕ):ℝ)/100000 = 0.085 by norm_num,
      show (↑(1110:ℕ):ℝ)/1000 = 1.11 by norm_num] using
      four hm H row1_1 l1 ⟨sq_nonneg _,h⟩ (by decide)
  rcases le_total (r μ ^ 2) (val 2279200000) with h|l3
  · simpa only [show val 1100000000 = 0.11 by norm_num [val,M],
      show (↑(8500:ℕ):ℝ)/100000 = 0.085 by norm_num,
      show (↑(1110:ℕ):ℝ)/1000 = 1.11 by norm_num] using
      four hm H row1_2 l2 ⟨sq_nonneg _,h⟩ (by decide)
  rcases le_total (r μ ^ 2) (val 2341700000) with h|l4
  · simpa only [show val 1100000000 = 0.11 by norm_num [val,M],
      show (↑(8500:ℕ):ℝ)/100000 = 0.085 by norm_num,
      show (↑(1110:ℕ):ℝ)/1000 = 1.11 by norm_num] using
      four hm H row1_3 l3 ⟨sq_nonneg _,h⟩ (by decide)
  rcases le_total (r μ ^ 2) (val 2433000000) with h|l5
  · simpa only [show val 1100000000 = 0.11 by norm_num [val,M],
      show (↑(8500:ℕ):ℝ)/100000 = 0.085 by norm_num,
      show (↑(1110:ℕ):ℝ)/1000 = 1.11 by norm_num] using
      four hm H row1_4 l4 ⟨sq_nonneg _,h⟩ (by decide)
  rcases le_total (r μ ^ 2) (val 2498600000) with h|l6
  · simpa only [show val 1100000000 = 0.11 by norm_num [val,M],
      show (↑(8500:ℕ):ℝ)/100000 = 0.085 by norm_num,
      show (↑(1110:ℕ):ℝ)/1000 = 1.11 by norm_num] using
      four hm H row1_5 l5 ⟨sq_nonneg _,h⟩ (by decide)
  have h : r μ ^ 2 ≤ val 2500000000 := by norm_num [val,M]; linarith only [hu]
  simpa only [show val 1100000000 = 0.11 by norm_num [val,M],
    show (↑(8500:ℕ):ℝ)/100000 = 0.085 by norm_num,
    show (↑(1110:ℕ):ℝ)/1000 = 1.11 by norm_num] using
    four hm H row1_6 l6 ⟨sq_nonneg _,h⟩ (by decide)

set_option maxHeartbeats 800000 in
theorem price_inner (hm : Standard μ) (H : ℝ) (hp : p μ ∈ Icc (0.35:ℝ) 0.39) :
    0.104 ≤ Band.margin lower upper (Fourier.k μ H) (F μ) (T μ) (L μ) 0.39508 0.11 ∧
    Band.cap upper (Fourier.k μ H) (F μ) (T μ) (L μ) 0.11 ≤ (1.03:ℝ)^2 := by
  obtain ⟨hl,hu⟩ := indices hm hp (by norm_num)
  have l0 : Dn (r μ ^ 2) 2275000000 := by norm_num [Dn,val,M]; linarith only [hl]
  rcases le_total (r μ ^ 2) (val 2294600000) with h|l1
  · simpa only [show val 1100000000 = 0.11 by norm_num [val,M],
      show (↑(10400:ℕ):ℝ)/100000 = 0.104 by norm_num,
      show (↑(1030:ℕ):ℝ)/1000 = 1.03 by norm_num] using
      four hm H row2_0 l0 ⟨sq_nonneg _,h⟩ (by decide)
  rcases le_total (r μ ^ 2) (val 2318700000) with h|l2
  · simpa only [show val 1100000000 = 0.11 by norm_num [val,M],
      show (↑(10400:ℕ):ℝ)/100000 = 0.104 by norm_num,
      show (↑(1030:ℕ):ℝ)/1000 = 1.03 by norm_num] using
      four hm H row2_1 l1 ⟨sq_nonneg _,h⟩ (by decide)
  rcases le_total (r μ ^ 2) (val 2349500000) with h|l3
  · simpa only [show val 1100000000 = 0.11 by norm_num [val,M],
      show (↑(10400:ℕ):ℝ)/100000 = 0.104 by norm_num,
      show (↑(1030:ℕ):ℝ)/1000 = 1.03 by norm_num] using
      four hm H row2_2 l2 ⟨sq_nonneg _,h⟩ (by decide)
  have h : r μ ^ 2 ≤ val 2379000000 := by norm_num [val,M]; linarith only [hu]
  simpa only [show val 1100000000 = 0.11 by norm_num [val,M],
    show (↑(10400:ℕ):ℝ)/100000 = 0.104 by norm_num,
    show (↑(1030:ℕ):ℝ)/1000 = 1.03 by norm_num] using
    four hm H row2_3 l3 ⟨sq_nonneg _,h⟩ (by decide)

set_option maxHeartbeats 800000 in
theorem price_final (hm : Standard μ) (H : ℝ) (hp : p μ ∈ Icc (0.35:ℝ) 0.39) :
    0.126 ≤ Band.margin lower upper (Fourier.k μ H) (F μ) (T μ) (L μ) 0.39508 0.055 ∧
    Band.cap upper (Fourier.k μ H) (F μ) (T μ) (L μ) 0.055 ≤ (1.01:ℝ)^2 := by
  obtain ⟨hl,hu⟩ := indices hm hp (by norm_num)
  have l0 : Dn (r μ ^ 2) 2275000000 := by norm_num [Dn,val,M]; linarith only [hl]
  rcases le_total (r μ ^ 2) (val 2288400000) with h|l1
  · simpa only [show val 550000000 = 0.055 by norm_num [val,M],
      show (↑(12600:ℕ):ℝ)/100000 = 0.126 by norm_num,
      show (↑(1010:ℕ):ℝ)/1000 = 1.01 by norm_num] using
      four hm H row3_0 l0 ⟨sq_nonneg _,h⟩ (by decide)
  rcases le_total (r μ ^ 2) (val 2306000000) with h|l2
  · simpa only [show val 550000000 = 0.055 by norm_num [val,M],
      show (↑(12600:ℕ):ℝ)/100000 = 0.126 by norm_num,
      show (↑(1010:ℕ):ℝ)/1000 = 1.01 by norm_num] using
      four hm H row3_1 l1 ⟨sq_nonneg _,h⟩ (by decide)
  rcases le_total (r μ ^ 2) (val 2326100000) with h|l3
  · simpa only [show val 550000000 = 0.055 by norm_num [val,M],
      show (↑(12600:ℕ):ℝ)/100000 = 0.126 by norm_num,
      show (↑(1010:ℕ):ℝ)/1000 = 1.01 by norm_num] using
      four hm H row3_2 l2 ⟨sq_nonneg _,h⟩ (by decide)
  rcases le_total (r μ ^ 2) (val 2352900000) with h|l4
  · simpa only [show val 550000000 = 0.055 by norm_num [val,M],
      show (↑(12600:ℕ):ℝ)/100000 = 0.126 by norm_num,
      show (↑(1010:ℕ):ℝ)/1000 = 1.01 by norm_num] using
      four hm H row3_3 l3 ⟨sq_nonneg _,h⟩ (by decide)
  have h : r μ ^ 2 ≤ val 2379000000 := by norm_num [val,M]; linarith only [hu]
  simpa only [show val 550000000 = 0.055 by norm_num [val,M],
    show (↑(12600:ℕ):ℝ)/100000 = 0.126 by norm_num,
    show (↑(1010:ℕ):ℝ)/1000 = 1.01 by norm_num] using
    four hm H row3_4 l4 ⟨sq_nonneg _,h⟩ (by decide)

end Zolotarev.Short.Grid
