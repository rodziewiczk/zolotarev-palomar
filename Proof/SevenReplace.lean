module

public import Proof.SevenBandIntegral

@[expose] public section

/-!
The binary law is now evaluated explicitly at the same scale as
the original law. Only the binary reference k depends on the threshold.
-/

noncomputable section
namespace Zolotarev.Seven.Comparison

open MeasureTheory Match Phase Frequency Set Real BerryEsseen

variable (k : ℕ)
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {D H t lam s : ℝ}

def V (D : ℝ) (tight : Bool) := √(sampleSize k) * ∫ s in half, vDensity k D tight s

def A (D : ℝ) := ∫ s in half, aDensity k D s

def binaryLow (μ : Measure ℝ) (H D : ℝ) := ∫ s in half, amp k (binary μ) H D s

def refAt (μ : Measure ℝ) (H D : ℝ) := 1/2 + binaryLow k μ H D + A k D

def reference (μ : Measure ℝ) (H : ℝ) := refAt k μ H (period μ)

lemma amp_int (hm : Standard μ) (H : ℝ) (hd : 0 < D) :
    IntegrableOn (amp k μ H D) (Icc 0 1) :=
  Fourier.amplitude_int hm _ _ (by positivity)

lemma low_int (hm : Standard μ) (H : ℝ) (hd : 0 < D) :
    IntegrableOn (amp k μ H D) half :=
  (amp_int k hm H hd).mono_set (fun _ hs => ⟨hs.1.le,by linarith [hs.2]⟩)

lemma high_int (hm : Standard μ) (H : ℝ) (hd : 0 < D) :
    IntegrableOn (amp k μ H D) hiHalf :=
  (amp_int k hm H hd).mono_set (fun _ hs => ⟨by linarith [hs.1],hs.2.le⟩)

lemma split (hm : Standard μ) (H : ℝ) (hd : 0 < D) :
    sampleIntegral k μ H D = 1/2 + (∫ s in half, amp k μ H D s) + ∫ s in hiHalf, amp k μ H D s := by
  have hh : Ioc (0:ℝ) (1/2) ∪ Ioc (1/2) 1 = Ioc 0 1 :=
    Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)
  have he : Disjoint (Ioc (0:ℝ) (1/2)) (Ioc (1/2) 1) :=
    Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_right _ _))
  have hl := low_int k hm H hd
  have hu := high_int k hm H hd
  rw [half,← integrableOn_Ioc_iff_integrableOn_Ioo] at hl
  rw [hiHalf,← integrableOn_Ioc_iff_integrableOn_Ioo] at hu
  change 1/2 + (∫ s in Ioo (0:ℝ) 1, amp k μ H D s) = _
  rw [← integral_Ioc_eq_integral_Ioo,← hh,setIntegral_union he measurableSet_Ioc hl hu,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo,add_assoc]
  rfl

theorem low_band (hm : Standard μ) {tight : Bool} (hd : zone μ D tight) (H : ℝ) :
    √(sampleSize k)*((∫ s in half, amp k μ H D s) - binaryLow k μ H D) ≤ excess μ * V k D tight := by
  have hp := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) ((two_period hm).trans hd.1)
  let _ := hm.binary_prob
  have hi := low_int k hm H hp
  have hj := low_int k hm.binary_standard H hp
  have hi' : IntegrableOn (fun s => amp k μ H D s - amp k (binary μ) H D s) half := hi.sub hj
  have hc : IntegrableOn (fun s => excess μ * vDensity k D tight s) half :=
    (v_int k D tight).const_mul _
  have hh := setIntegral_mono_on hi' hc (show MeasurableSet half from measurableSet_Ioo)
    (fun s hs => low_loss k hm hd H hs)
  rw [integral_sub hi hj,integral_const_mul] at hh
  rw [V,binaryLow,mul_left_comm (excess μ)]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

theorem high_band (hm : Standard μ) (hv : Valid μ lam) (H : ℝ) :
    (∫ s in hiHalf, amp k μ H (costScale μ lam) s) ≤ A k (costScale μ lam) := by
  have hi := high_int k hm H (Phase.scale_pos hm hv.lam_nn)
  rw [reflect_integral]
  exact setIntegral_mono_on (reflect_int hi) (a_int k _) measurableSet_Ioo
    (fun s hs => high_loss k hm hv H hs)

theorem compare_at (hm : Standard μ) (hv : Valid μ lam)
    {tight : Bool} (hd : zone μ (costScale μ lam) tight) (H : ℝ) :
    √(sampleSize k)*(sampleIntegral k μ H (costScale μ lam) - refAt k μ H (costScale μ lam)) ≤
      excess μ * V k (costScale μ lam) tight := by
  rw [split k hm H (Phase.scale_pos hm hv.lam_nn),refAt]
  linarith only [low_band k hm hd H,mul_le_mul_of_nonneg_left (high_band k hm hv H)
    (sqrt_nonneg ((sampleSize k):ℝ))]

end Zolotarev.Seven.Comparison
