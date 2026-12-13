module

public import Proof.ShortIntegral

@[expose] public section

/-! The retained quadratic phase inequality for the actual fourfold sum.
Only scalar inequalities on the binary parameters remain in its premises. -/

noncomputable section
namespace Zolotarev.Short
open MeasureTheory Match Phase Frequency Band Set Real BerryEsseen
open Seven.Comparison (norm_K k_bound)
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {H d : ℝ}

lemma lo_subset : lowInterval ⊆ Icc (0:ℝ) 1 :=
  fun _ hs => ⟨hs.1,by linarith [hs.2]⟩

lemma hi_subset : highInterval ⊆ Icc (0:ℝ) 1 :=
  fun _ hs => ⟨by linarith [hs.1],hs.2⟩

theorem data_four (hm : Standard μ) (H d : ℝ) :
    Integrals lower upper (Fourier.k μ H) (F μ) (G μ) (T μ) (L μ) d := by
  have hF := term_F hm 4 H
  have hG := term_G hm 4 H
  have hf := continuous_F hm
  have hg := continuous_G μ
  have ht : Continuous (T μ) := by unfold T y; fun_prop
  have hl : Continuous (L μ) := by unfold L y; fun_prop
  have hi := hF.mono_set hi_subset
  have hj := hG.mono_set hi_subset
  refine ⟨hF.mono_set lo_subset,hG.mono_set lo_subset,hi,hj,?_,?_,?_,?_,?_⟩
  · exact (upper_int (f := fun s => ‖F μ s‖^4) (by fun_prop) μ H).sub hi
  · exact (upper_int (f := fun s => ‖G μ s‖^4) (by fun_prop) μ H).sub hj
  · unfold lowPrice
    apply lower_int
    fun_prop
  · unfold highPrice
    simp_rw [mul_assoc]
    apply upper_int
    fun_prop
  · unfold allowance
    simp_rw [mul_assoc]
    apply upper_int
    fun_prop

theorem retained_four (hm : Standard μ) (hw : Four.FirstWindow μ H)
    (ha : Four.Above μ H) {a b : ℝ} (hd : excess μ ≤ d)
    (hcost : a ≤ Band.margin lower upper (Fourier.k μ H) (F μ) (T μ) (L μ) 0.39508 d)
    (hb : 0 ≤ b) (hcap : Band.cap upper (Fourier.k μ H) (F μ) (T μ) (L μ) d ≤ b^2) :
    let U₀ := U μ (Fourier.k μ H) 0.39508 (gaussianCDF (H/2))
    let V₀ := V μ (Fourier.k μ H) 0.39508 (gaussianCDF (H/2))
    a*(4*excess μ) +
      (max (√(U₀-V₀)-b*(4*excess μ)) 0)^2 ≤ U₀ := by
  have hmain := Fourier.four_main hm H
  have hbad : 0.39508*ρ μ < 2*((iid μ 4).real {x | S x ≤ H}-gaussianCDF (H/2)) := by
    change Four.lowConstant*ρ μ < √(↑(4:ℕ):ℝ)*((iid μ 4).real {x | S x ≤ H} -
      gaussianCDF (H/√(↑(4:ℕ):ℝ))) at ha
    rw [Nat.cast_ofNat,show √(4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num)]] at ha
    norm_num [Four.lowConstant] at ha ⊢
    exact ha
  dsimp only
  refine four_band (V₀ := 8*(1/2-gaussianCDF (H/2))-4*0.39508*B μ)
    (data_four hm H d) (estimates hm (side_four hw)) hm.excess_nonneg hd
    ?_ ?_ rfl hcost hb hcap
  · unfold excess
    linarith
  · unfold V
    ring

end Zolotarev.Short
