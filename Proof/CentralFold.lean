module

public import Proof.CentralLeading
public import Proof.SevenBandIntegral

@[expose] public section

/-! Fold the upper frequency band over the lower one and change variables
on the same half-line as the Gaussian inversion integral. -/
noncomputable section
namespace Zolotarev.Central
open MeasureTheory Set Real Seven.Comparison BerryEsseen Match Phase Frequency Bridge

def folded (f : ℝ → ℝ) : ℝ → ℝ := half.indicator (fun s => f s + f (1-s))

lemma fold_data {f : ℝ → ℝ} (hf : IntegrableOn f (Icc 0 1)) :
    IntegrableOn (folded f) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), folded f s) = ∫ s in Ioo (0:ℝ) 1, f s := by
  have hl : IntegrableOn f half := hf.mono_set (fun _ hs => ⟨hs.1.le,by linarith [hs.2]⟩)
  have hu : IntegrableOn f hiHalf := hf.mono_set (fun _ hs => ⟨by linarith [hs.1],hs.2.le⟩)
  have hi : IntegrableOn (fun s => f s + f (1-s)) half := hl.add (reflect_int hu)
  have hs : MeasurableSet half := measurableSet_Ioo
  refine ⟨(hi.integrable_indicator hs).integrableOn,?_⟩
  have hh : Ioc (0:ℝ) (1/2) ∪ Ioc (1/2) 1 = Ioc 0 1 :=
    Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)
  have he : Disjoint (Ioc (0:ℝ) (1/2)) (Ioc (1/2) 1) :=
    Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_right _ _))
  have hl' : IntegrableOn f (Ioc 0 (1/2)) := by rw [integrableOn_Ioc_iff_integrableOn_Ioo];exact hl
  have hu' : IntegrableOn f (Ioc (1/2) 1) := by rw [integrableOn_Ioc_iff_integrableOn_Ioo];exact hu
  rw [folded,setIntegral_indicator hs,inter_eq_self_of_subset_right (show half ⊆ Ioi 0 from
    fun _ h => h.1),integral_add hl (reflect_int hu),← reflect_integral,
    ← integral_Ioc_eq_integral_Ioo,← hh,setIntegral_union he measurableSet_Ioc hl' hu',
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  rfl

def length (μ : Measure ℝ) := period μ + excess μ
def step (μ : Measure ℝ) (n : ℕ) := length μ / (2*π*√n)
def signal (μ : Measure ℝ) (n : ℕ) (x : ℝ) :=
  Fourier.amplitude μ n (2*π/length μ) (x*√n)

def spectrum (μ : Measure ℝ) (n : ℕ) (x u : ℝ) :=
  length μ/(2*π*ρ μ) * folded (signal μ n x) (step μ n*u) -
  (√n/ρ μ * (1/π)) * (sin (u*x)/u * exp (-u^2/2))

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ}

lemma length_pos (hm : Standard μ) : 0 < length μ :=
  add_pos_of_pos_of_nonneg (one_div_pos.mpr hm.r_pos) hm.excess_nonneg

lemma step_pos (hm : Standard μ) (hn : 0 < n) : 0 < step μ n :=
  div_pos (length_pos hm) (by positivity)

lemma spectrum_data (hm : Standard μ) (hn : 0 < n) (x : ℝ) :
    IntegrableOn (spectrum μ n x) (Ioi 0) ∧
    (∫ u in Ioi (0:ℝ), spectrum μ n x u) =
      √n/ρ μ * (1/2 + (∫ s in Ioo (0:ℝ) 1, signal μ n x s) - gaussianCDF x) := by
  have hp := length_pos hm
  have hs := step_pos hm hn
  have hf : IntegrableOn (signal μ n x) (Icc 0 1) :=
    Fourier.amplitude_int hm n _ (by positivity)
  obtain ⟨hi,he⟩ := fold_data hf
  have ha := (integrableOn_Ioi_comp_mul_left_iff (folded (signal μ n x)) 0 hs).mpr
    (by simpa only [mul_zero] using hi)
  have hl := ha.const_mul (length μ/(2*π*ρ μ))
  have hu := (integrableOn_gilPelaez_gaussian x).const_mul (√n/ρ μ*(1/π))
  refine ⟨hl.sub hu,?_⟩
  unfold spectrum
  rw [integral_sub hl hu,integral_const_mul,integral_const_mul,
    integral_comp_mul_left_Ioi (folded (signal μ n x)) 0 hs,mul_zero,smul_eq_mul,he,
    gaussianCDF_eq_gilPelaez,step]
  have hr : 0 < ρ μ := zero_lt_one.trans_le (rho_ge_one hm)
  generalize (∫ u in Ioi (0:ℝ), sin (u*x)/u * exp (-u^2/2)) = a
  field_simp
  ring

end Zolotarev.Central
