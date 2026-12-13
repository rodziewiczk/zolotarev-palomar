module

public import Proof.UniformModel

@[expose] public section

noncomputable section
namespace Zolotarev.Uniform
open MeasureTheory Set Real BerryEsseen Match Phase Frequency Seven.Comparison Seven.Tariff
open Central (gauss)

variable {d n k : ℕ} {D a s t u : ℝ}

open Central (wave0 wave2)
open Large (g_mass scale_int scale_eq)

lemma modelV_data : IntegrableOn modelV (Ioi 0) ∧ (∫ s in Ioi (0:ℝ), modelV s) ≤ 0.11 := by
  have he : modelV = fun v : ℝ => 14/(5.6^2) * wave2 0 (5.6*v) +
      0.01/2^2 * wave2 0 (2*v) := by
    funext v
    simp only [modelV,gauss,wave2,wave0,mul_zero,cos_zero]
    ring
  have ha := (scale_int (Central.wave2_int 0) (by norm_num : (0:ℝ)<5.6)).const_mul (14/(5.6^2))
  have hb := (scale_int (Central.wave2_int 0) (by norm_num : (0:ℝ)<2)).const_mul (0.01/2^2)
  rw [he]
  refine ⟨ha.add hb,?_⟩
  rw [integral_add ha hb,integral_const_mul,integral_const_mul,
    scale_eq (wave2 0) (by norm_num : (0:ℝ)<5.6),scale_eq (wave2 0) (by norm_num : (0:ℝ)<2),
    Central.second_transform]
  norm_num
  linarith [g_mass]

lemma modelG_data : IntegrableOn modelG (Ioi 0) ∧ (∫ s in Ioi (0:ℝ), modelG s) ≤ 0.233 := by
  have he : modelG = fun v : ℝ => 1.875/5^2 * wave2 0 (5*v) +
      wave0 0 (6.1*v) + 0.005 * wave0 0 v := by
    funext v
    simp only [modelG,gauss,wave2,wave0,mul_zero,cos_zero]
    ring
  have ha := (scale_int (Central.wave2_int 0) (by norm_num : (0:ℝ)<5)).const_mul (1.875/5^2)
  have hb := scale_int (Central.wave0_int 0) (by norm_num : (0:ℝ)<6.1)
  have hc := (Central.wave0_int 0).const_mul 0.005
  have hd : IntegrableOn (fun s => 1.875/5^2 * wave2 0 (5*s) +
      wave0 0 (6.1*s)) (Ioi 0) := ha.add hb
  rw [he]
  refine ⟨(ha.add hb).add hc,?_⟩
  rw [integral_add hd hc,integral_add ha hb,integral_const_mul,integral_const_mul,
    scale_eq (wave2 0) (by norm_num : (0:ℝ)<5),scale_eq (wave0 0) (by norm_num : (0:ℝ)<6.1),
    Central.second_transform,
    show (∫ u in Ioi (0:ℝ), wave0 0 u) = _ from integral_Ioi_cos_mul_exp_neg_sq_div_two 0]
  norm_num
  linarith [g_mass]

lemma transfer (ha : 16 ≤ a) {f m : ℝ → ℝ} (hi : IntegrableOn f half)
    (hm : IntegrableOn m (Ioi 0)) (hn : ∀ s, 0 ≤ m s) (h : ∀ s ∈ half, f s ≤ a*m (a*s)) :
    (∫ s in half, f s) ≤ ∫ s in Ioi (0:ℝ), m s := by
  have hp : 0 < a := by linarith
  have hx : IntegrableOn (fun s => a*m (a*s)) (Ioi 0) := (scale_int hm hp).const_mul a
  have hs : half ⊆ Ioi 0 := fun _ h => h.1
  have hh := setIntegral_mono_on hi (hx.mono_set hs) measurableSet_Ioo h
  have he := hh.trans (setIntegral_mono_set hx (by
    filter_upwards with u
    exact mul_nonneg hp.le (hn _)) (by filter_upwards with u; exact @hs u))
  rw [integral_const_mul,scale_eq _ hp,mul_inv_cancel_left₀ hp.ne'] at he
  exact he

theorem analytic (ha : 16 ≤ a) : Good a 0.11 0.234 := by
  intro F H hF hH hf hh
  have hv := (transfer ha hF modelV_data.1 (by intro u;unfold modelV gauss; positivity)
    (fun s hs => (hf s hs).trans (freq_model ha hs))).trans modelV_data.2
  have hg := (transfer ha hH modelG_data.1 (by intro u;unfold modelG gauss; positivity)
    (fun s hs => (hh s hs).trans (move_model ha hs))).trans modelG_data.2
  exact ⟨hv,by linarith only [hg,end_small ha]⟩

end Zolotarev.Uniform
