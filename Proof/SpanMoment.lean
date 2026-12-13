module

public import Proof.SpanModel

@[expose] public section

noncomputable section
namespace Zolotarev.Span
open MeasureTheory ProbabilityTheory Set Real BerryEsseen Bridge Seven.Smoothing
open Large (scale_int scale_eq g_mass)
open Central (gauss wave0 wave2)

lemma model_eq : model = fun v : ℝ => 12.25/(5.4^2) * wave2 0 (5.4*v) +
    (1/25)/3^2 * wave2 0 (3*v) + 1.4 * wave0 0 (6*v) := by
  funext v
  simp only [model,gauss,wave2,wave0,mul_zero,cos_zero]
  ring

lemma model_data : IntegrableOn model (Ioi 0) ∧ (∫ s in Ioi (0:ℝ), model s) ≤ 0.395 := by
  have ha := (scale_int (Central.wave2_int 0) (by norm_num : (0:ℝ)<5.4)).const_mul (12.25/(5.4^2))
  have hb := (scale_int (Central.wave2_int 0) (by norm_num : (0:ℝ)<3)).const_mul ((1/25)/3^2)
  have hc := (scale_int (Central.wave0_int 0) (by norm_num : (0:ℝ)<6)).const_mul 1.4
  have hd : IntegrableOn (fun s => 12.25/(5.4^2) * wave2 0 (5.4*s) +
      (1/25)/3^2 * wave2 0 (3*s)) (Ioi 0) := ha.add hb
  rw [model_eq]
  refine ⟨(ha.add hb).add hc,?_⟩
  rw [integral_add hd hc,integral_add ha hb,integral_const_mul,integral_const_mul,integral_const_mul,
    scale_eq (wave2 0) (by norm_num : (0:ℝ)<5.4),scale_eq (wave2 0) (by norm_num : (0:ℝ)<3),
    scale_eq (wave0 0) (by norm_num : (0:ℝ)<6),Central.second_transform,
    show (∫ u in Ioi (0:ℝ), wave0 0 u) = _ from integral_Ioi_cos_mul_exp_neg_sq_div_two 0]
  norm_num
  linarith [g_mass]

theorem low_total {l : ℝ} (hl : 16 ≤ l) {L : ℝ → ℝ} (hi : IntegrableOn L (Ioc 0 τ))
    (hL : ∀ s ∈ Ioo 0 τ, L s ≤ band l 1.4 s) :
    l*(∫ s in Ioc 0 τ, L s) ≤ 0.395 := by
  have hp : 0 < l := by linarith
  have hm := scale_int model_data.1 hp
  have hs : Ioo (0:ℝ) τ ⊆ Ioi 0 := fun _ h => h.1
  rw [integral_Ioc_eq_integral_Ioo]
  have hh := setIntegral_mono_on (hi.mono_set Ioo_subset_Ioc_self) (hm.mono_set hs)
    measurableSet_Ioo (fun s h => (hL s h).trans (low_model hl h))
  have he := hh.trans (setIntegral_mono_set hm (by
    filter_upwards with u
    unfold model gauss
    positivity) (by filter_upwards with u; exact @hs u))
  rw [scale_eq _ hp] at he
  apply (mul_le_mul_of_nonneg_left he hp.le).trans
  rw [mul_inv_cancel_left₀ hp.ne']
  exact model_data.2

end Zolotarev.Span
