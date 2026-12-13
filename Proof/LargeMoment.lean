module

public import Proof.LargeSmooth

@[expose] public section

noncomputable section
namespace Zolotarev.Large
open MeasureTheory ProbabilityTheory Set Real BerryEsseen Bridge Seven.Smoothing
open Central (gauss wave0 wave2)

lemma scale_int {f : ℝ → ℝ} (hi : IntegrableOn f (Ioi 0)) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s => f (a*s)) (Ioi 0) :=
  (integrableOn_Ioi_comp_mul_left_iff f 0 ha).mpr (by simpa only [mul_zero] using hi)

lemma scale_eq (f : ℝ → ℝ) {a : ℝ} (ha : 0 < a) :
    (∫ s in Ioi (0:ℝ), f (a*s)) = a⁻¹*(∫ u in Ioi (0:ℝ), f u) := by
  rw [integral_comp_mul_left_Ioi f 0 ha,mul_zero,smul_eq_mul]

lemma model_eq : model = fun v : ℝ => 16/(5.4^2) * wave2 0 (5.4*v) +
    (1/8)/3^2 * wave2 0 (3*v) + wave0 0 (6*v) := by
  funext v
  simp only [model,gauss,wave2,wave0,mul_zero,cos_zero]
  ring

lemma g_mass : π * gaussianPDFReal 0 1 0 ≤ 1.26 := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one,sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
    neg_zero,zero_div,exp_zero,mul_one,← div_eq_mul_inv]
  rw [div_le_iff₀ (by positivity)]
  change π ≤ 1.26 * normalScale
  linarith [normalScale_window.1,pi_lt_d4]

lemma model_data : IntegrableOn model (Ioi 0) ∧ (∫ s in Ioi (0:ℝ), model s) ≤ 0.35 := by
  have ha := (scale_int (Central.wave2_int 0) (by norm_num : (0:ℝ)<5.4)).const_mul (16/(5.4^2))
  have hb := (scale_int (Central.wave2_int 0) (by norm_num : (0:ℝ)<3)).const_mul ((1/8)/3^2)
  have hc := scale_int (Central.wave0_int 0) (by norm_num : (0:ℝ)<6)
  have hd : IntegrableOn (fun s => 16/(5.4^2) * wave2 0 (5.4*s) +
      (1/8)/3^2 * wave2 0 (3*s)) (Ioi 0) := ha.add hb
  rw [model_eq]
  refine ⟨(ha.add hb).add hc,?_⟩
  rw [integral_add hd hc,integral_add ha hb,integral_const_mul,integral_const_mul,
    scale_eq (wave2 0) (by norm_num : (0:ℝ)<5.4),scale_eq (wave2 0) (by norm_num : (0:ℝ)<3),
    scale_eq (wave0 0) (by norm_num : (0:ℝ)<6),Central.second_transform,
    show (∫ u in Ioi (0:ℝ), wave0 0 u) = _ from integral_Ioi_cos_mul_exp_neg_sq_div_two 0]
  norm_num
  linarith [g_mass]

theorem low_total {l : ℝ} (hl : 16 ≤ l) {L : ℝ → ℝ} (hi : IntegrableOn L (Ioc 0 τ))
    (hL : ∀ s ∈ Ioo 0 τ, L s ≤ low l s) :
    l*(∫ s in Ioc 0 τ, L s) ≤ 0.35 := by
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

end Zolotarev.Large
