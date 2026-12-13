module

public import Proof.ShortIntegral

@[expose] public section

/-! A cubic comparison. Above 2/3 the function x^(3/2) is applied
to squared moduli in [0,1], which costs a factor of at most 3/2. -/

noncomputable section
namespace Zolotarev.Short
open MeasureTheory Match Phase Frequency Band Set Real BerryEsseen
open Seven.Comparison (norm_K k_bound)
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {H d : ℝ}

def cubic (k f : ℂ) (t : ℝ) :=
  ‖k‖*t*(3*‖f‖^2+3*0.06*t+(0.06*t)^2)

lemma cubic_price {f g : ℂ} {t δ : ℝ} (k : ℂ) (ht : 0 ≤ t) (hδ : 0 ≤ δ)
    (hd : δ ≤ 0.06) (hf : ‖f‖ ≤ 1) (he : ‖g-f‖ ≤ δ*t) :
    (k*g^3).re-(k*f^3).re ≤ δ*cubic k f t := by
  have hh : ‖g‖ ≤ ‖f‖ + 0.06*t := by
    linarith [norm_sub_norm_le g f,mul_le_mul_of_nonneg_right hd ht]
  have hu : ‖g^2+g*f+f^2‖ ≤ 3*‖f‖^2+3*0.06*t+(0.06*t)^2 := by
    apply (norm_add_le _ _).trans
    apply (add_le_add_left (norm_add_le _ _) _).trans
    rw [norm_pow,norm_mul,norm_pow]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hh 2,
      mul_le_mul_of_nonneg_right hh (norm_nonneg f),mul_le_mul_of_nonneg_right hf ht]
  rw [← Complex.sub_re,show k*g^3-k*f^3=k*(g-f)*(g^2+g*f+f^2) by ring]
  apply (Complex.re_le_norm _).trans
  rw [norm_mul,norm_mul]
  have he' := mul_le_mul_of_nonneg_left he (norm_nonneg k)
  exact (mul_le_mul he' hu (norm_nonneg _) (by positivity)).trans (le_of_eq (by unfold cubic; ring))

lemma lip_cube {a b e : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (he : 0 ≤ e) (h : a^2 ≤ b^2 + e) : a^3 ≤ b^3 + 3/2*e := by
  rcases le_total a b with hl|hl
  · linarith only [pow_le_pow_left₀ ha.1 hl 3,he]
  have hh : 2*(a^2+a*b+b^2) ≤ 3*(a+b) := by
    nlinarith [sq_nonneg (a-b),ha.1,ha.2,hb.1,hb.2]
  linarith only [h,mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hl)]

lemma cubic_high {f g : ℂ} {l δ : ℝ} (k : ℂ) (hl : 0 ≤ l) (hδ : 0 ≤ δ)
    (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) (he : ‖g‖^2 ≤ ‖f‖^2 + δ*l) :
    (k*g^3).re ≤ ‖k‖*‖f‖^3 + δ*(‖k‖*(3/2*l)) := by
  apply (Complex.re_le_norm _).trans
  rw [norm_mul,norm_pow]
  have hh := lip_cube ⟨norm_nonneg _,hg⟩ ⟨norm_nonneg _,hf⟩ (mul_nonneg hδ hl) he
  linarith only [mul_le_mul_of_nonneg_left hh (norm_nonneg k)]

def lowThree (μ : Measure ℝ) (H : ℝ) (s : ℝ) :=
  cubic (Fourier.k μ H s) (F μ s) (T μ s)

def highThree (μ : Measure ℝ) (H : ℝ) (s : ℝ) :=
  ‖Fourier.k μ H s‖*(3/2*L μ s)

def edgeThree (μ : Measure ℝ) (H : ℝ) (s : ℝ) :=
  ‖Fourier.k μ H s‖*‖F μ s‖^3

lemma lowThree_int (hm : Standard μ) (H : ℝ) : Integrable (lowThree μ H) lower := by
  have hf := continuous_F hm
  have ht : Continuous (T μ) := by unfold T y; fun_prop
  unfold lowThree cubic
  apply lower_int
  fun_prop

lemma highThree_int (μ : Measure ℝ) (H : ℝ) : Integrable (highThree μ H) upper := by
  unfold highThree
  apply upper_int
  unfold L y
  fun_prop

lemma edgeThree_int (hm : Standard μ) (H : ℝ) : Integrable (edgeThree μ H) upper := by
  have hf := continuous_F hm
  unfold edgeThree
  apply upper_int
  fun_prop

end Zolotarev.Short
