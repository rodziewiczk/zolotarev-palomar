module

public import Proof.ShortPanels

@[expose] public section

/-! Sums over the lower two thirds and the reflected final third.
Open endpoints do not affect a Lebesgue integral. -/

noncomputable section
namespace Zolotarev.Short.Grid

open MeasureTheory Match Frequency Band Set Real BerryEsseen
open Seven.FP Seven.Tariff Seven.Comparison

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {H s x a b : ℝ} {i j v w k N d : ℕ}


lemma integral_low (hm : Standard μ) (H : ℝ) (three : Bool)
    (hv : Dn (r μ ^ 2) v) (hw : Up (r μ ^ 2) w)
    (ha : Up a d) (hc : three = true → a = 0.06) (hn : 0 < N) :
    (∫ s, lowValue three a μ H s ∂lower) ≤
      val (addTiles (lowTile three v w d N) (4*N)) / (↑(6*N:ℕ):ℝ) := by
  have hh : (↑(4*N:ℕ):ℝ)/(↑(6*N:ℕ):ℝ) = 2/3 := by push_cast; field_simp; ring
  have hi : IntegrableOn (lowValue three a μ H) (Icc 0 (2/3)) := by
    rw [integrableOn_Icc_iff_integrableOn_Ico]
    cases three
    · exact (data_four hm H a).priceI
    · exact lowThree_int hm H
  rw [integrableOn_Icc_iff_integrableOn_Ioc,← hh] at hi
  have ht := sum_tiles (w := lowTile three v w d N) (by omega : 0 < 6*N) hi
    (fun _ hk _ hs => low_panel hm H three hv hw ha hc hn hk hs) (le_refl _)
  rw [hh] at ht
  rw [lower,lowInterval,integral_Ico_eq_integral_Ioc]
  exact ht

lemma reverse_top {f : ℝ → ℝ} (hf : Integrable f upper) :
    IntegrableOn (fun s => f (1-s)) (Ioc 0 (1/3)) ∧
    (∫ s, f s ∂upper) = ∫ s in Ioc (0:ℝ) (1/3), f (1-s) := by
  change IntegrableOn f (Icc (2/3:ℝ) 1) at hf
  rw [integrableOn_Icc_iff_integrableOn_Ioc,
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at hf
  have ht := (hf.comp_sub_left 1).symm
  rw [sub_self,show (1:ℝ)-2/3=1/3 by ring,
    intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at ht
  refine ⟨ht,?_⟩
  rw [upper,highInterval,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num),← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_comp_sub_left f 1]
  norm_num

lemma integral_high (hm : Standard μ) (H : ℝ) (three budget : Bool)
    (hv : Dn (r μ ^ 2) v) (hw : Up (r μ ^ 2) w)
    (ha : Up a d) (hn : 0 < N) :
    (∫ s, highValue three budget a μ H s ∂upper) ≤
      val (addTiles (highTile three budget v w d N) (2*N)) / (↑(6*N:ℕ):ℝ) := by
  have hh : (↑(2*N:ℕ):ℝ)/(↑(6*N:ℕ):ℝ) = 1/3 := by push_cast; field_simp; ring
  have hi : Integrable (highValue three budget a μ H) upper := by
    cases three
    · cases budget
      · exact (data_four hm H a).priceJ
      · exact (data_four hm H a).budget
    · exact highThree_int μ H
  obtain ⟨hi',he⟩ := reverse_top hi
  rw [he,← hh]
  rw [← hh] at hi'
  exact sum_tiles (w := highTile three budget v w d N) (by omega : 0 < 6*N) hi'
    (fun _ hk _ hs => high_panel hm H three budget hv hw ha hn hk hs) (le_refl _)

lemma total_bound (hm : Standard μ) (H : ℝ) (three : Bool)
    (hv : Dn (r μ ^ 2) v) (hw : Up (r μ ^ 2) w)
    (ha : Up a d) (hc : three = true → a = 0.06) (hn : 0 < N) :
    (∫ s, lowValue three a μ H s ∂lower) + (∫ s, highValue three false a μ H s ∂upper) ≤
      val (total three v w d N) / (↑(6*N:ℕ):ℝ) := by
  rw [total,val_add,add_div]
  exact add_le_add (integral_low hm H three hv hw ha hc hn) (integral_high hm H three false hv hw ha hn)

end Zolotarev.Short.Grid
