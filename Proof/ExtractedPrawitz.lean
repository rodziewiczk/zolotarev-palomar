module
public import Proof.ExtractedSmoothing
@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Real Topology

namespace BerryEsseen
private theorem continuous_charFun_of_isFiniteMeasure (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Continuous (MeasureTheory.charFun μ) := by
  have h : Continuous (fun t : ℝ =>
      ∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂μ) := by
    refine continuous_of_dominated
      (fun _ => Continuous.aestronglyMeasurable (by fun_prop))
      (fun t => ae_of_all _ fun x => ?_)
      (integrable_const (1 : ℝ))
      (ae_of_all _ fun _ => by fun_prop)
    have hexp : Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) =
        Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) := by push_cast; rfl
    rw [hexp, Complex.norm_exp_ofReal_mul_I]
  exact h.congr fun t => (MeasureTheory.charFun_apply_real t).symm

/-- Closed-CDF scaling equality `closedCDF (normalizedSumLaw P n) x = closedCDF (rawSumLaw P n) (x * √n)`
for `0 < n` (including threshold atoms). -/
theorem closedCDF_normalizedSumLaw_eq_rawSumLaw (P : ProbabilityMeasure ℝ) {n : ℕ}
    (hn : 0 < n) (x : ℝ) :
    closedCDF (normalizedSumLaw P n) x = closedCDF (rawSumLaw P n) (x * Real.sqrt (n : ℝ)) := by
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hx : x = (x * Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ) := by field_simp [hsqrt_pos.ne']
  conv_lhs => rw [hx]
  rw [closedCDF_normalizedSumLaw_raw P n hn (x * Real.sqrt (n : ℝ))]
  unfold closedCDF rawSumLaw
  rw [map_measureReal_apply (measurable_rawSum n) measurableSet_Iic]
  rfl

/-- Integrability of the Beurling complex oscillatory integrand on `Set.Ioc ε 1` for `0 < ε`. -/
private theorem integrableOn_beurling_integrand (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {ε : ℝ} (hε : 0 < ε) (A h : ℝ) :
    IntegrableOn
      (fun t : ℝ =>
        prawitzKernelK t *
          Complex.exp (-Complex.I * (A : ℂ) * (t : ℂ) * (h : ℂ)) *
          MeasureTheory.charFun μ (A * t))
      (Set.Ioc ε 1) := by
  by_cases hε1 : 1 ≤ ε
  · rw [Set.Ioc_eq_empty (not_lt.mpr hε1)]
    exact integrableOn_empty
  · have _hε_lt1 : ε < 1 := lt_of_not_ge hε1
    obtain ⟨M, _, hM⟩ := exists_norm_prawitzKernelK2_sub_I_div_bound_on_Ioo
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    have hcont_cf : Continuous (fun t : ℝ => MeasureTheory.charFun μ (A * t)) :=
      (continuous_charFun_of_isFiniteMeasure μ).comp (by fun_prop)
    have hmeasK : Measurable prawitzKernelK := by
      unfold prawitzKernelK prawitzCotReal; fun_prop
    refine (integrableOn_const (hs := by simp) (C := M + 1 / (Real.pi * ε))).mono'
      ((hmeasK.mul (by fun_prop) |>.mul hcont_cf.measurable).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : 0 < t := hε.trans ht.1
    have hexp_norm : ‖Complex.exp (-Complex.I * (A : ℂ) * (t : ℂ) * (h : ℂ))‖ = 1 := by
      have harg : -Complex.I * (A : ℂ) * (t : ℂ) * (h : ℂ) =
          ((-A * t * h : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have hcf_norm : ‖MeasureTheory.charFun μ (A * t)‖ ≤ 1 :=
      (MeasureTheory.norm_charFun_le _).trans (by simp)
    have hK_le : ‖prawitzKernelK t‖ ≤ ‖prawitzKernelK2 t‖ := by
      unfold prawitzKernelK2
      rw [norm_mul, Complex.norm_ofNat]
      linarith [norm_nonneg (prawitzKernelK t)]
    have hK2 : ‖prawitzKernelK2 t‖ ≤ M + 1 / (Real.pi * ε) := by
      have hsplit : prawitzKernelK2 t =
          (prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)) +
            Complex.I / ((Real.pi * t : ℝ) : ℂ) := by ring
      rw [hsplit]
      have hI : ‖Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ ≤ 1 / (Real.pi * ε) := by
        rw [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (mul_pos Real.pi_pos ht0)]
        exact one_div_le_one_div_of_le (mul_pos Real.pi_pos hε)
          (mul_le_mul_of_nonneg_left ht.1.le Real.pi_pos.le)
      exact (norm_add_le _ _).trans (add_le_add (hM t ⟨ht0, ht.2⟩) hI)
    rw [norm_mul, norm_mul, hexp_norm, mul_one]
    exact (mul_le_of_le_one_right (norm_nonneg _) hcf_norm).trans (hK_le.trans hK2)

/-- **One-sided positive Prawitz smoothing inequality** (`sections/fourier.tex`, lines 1940–1948),
consuming `w2-c`'s exact `closedCDF_le_beurling_limit` contract on `rawSumLaw P n` at `H = x * √n`. -/
theorem closedCDF_sub_gaussianCDF_le_prawitzFourTermBound_of_beurling
    (hbeurling : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      Integrable (fun y : ℝ => y) μ → ∀ (h : ℝ) {A : ℝ}, 0 < A →
        ∃ L : ℝ,
          Filter.Tendsto
            (fun ε : ℝ => (1 / 2 : ℝ) +
              2 * (∫ t in Set.Ioc ε 1,
                prawitzKernelK t *
                  Complex.exp (-Complex.I * (A : ℂ) * (t : ℂ) * (h : ℂ)) *
                  MeasureTheory.charFun μ (A * t)).re)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds L) ∧
          closedCDF μ h ≤ L)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) {τ : ℝ} (hτ : τ ∈ Set.Ioc 0 1) (x : ℝ) :
    closedCDF (normalizedSumLaw P n) x - gaussianCDF x ≤ prawitzFourTermBound P n c τ := by
  set H := x * Real.sqrt (n : ℝ)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hx_eq : x = H / Real.sqrt (n : ℝ) := by dsimp [H]; field_simp [hsqrt_pos.ne']
  have hint_raw : Integrable (fun y : ℝ => y) (rawSumLaw P n) :=
    integrable_id_of_integrable_sq (integrable_sq_rawSumLaw hP n)
  obtain ⟨L, hL_tendsto, hL_ge⟩ := hbeurling (rawSumLaw P n) hint_raw H hc
  let g_gp : ℝ → ℝ := fun t =>
    (1 / Real.pi) * (Real.sin (c * t * H) / t * Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2))
  have hg_gp_int : IntegrableOn g_gp (Set.Ioi 0) :=
    (integrableOn_gilPelaez_gaussian_scaled hn hc H).const_mul (1 / Real.pi)
  have hphi_eq : gaussianCDF x = 1 / 2 + ∫ t in Set.Ioi (0 : ℝ), g_gp t := by
    rw [hx_eq, gaussianCDF_div_sqrt_eq_gilPelaez hn hc H, ← integral_const_mul]
  let B : ℝ → ℝ := fun ε => (1 / 2 : ℝ) +
    2 * (∫ t in Set.Ioc ε 1,
      prawitzKernelK t *
        Complex.exp (-Complex.I * (c : ℂ) * (t : ℂ) * (H : ℂ)) *
        MeasureTheory.charFun (rawSumLaw P n) (c * t)).re
  have hbound_ev : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      B ε - gaussianCDF x ≤ prawitzFourTermBound P n c τ - ∫ t in Set.Ioc 0 ε, g_gp t := by
    filter_upwards [Ioo_mem_nhdsGT hτ.1] with ε hε
    have hε0 : 0 < ε := hε.1
    have hετ : ε < τ := hε.2
    have hB_re :
        B ε - 1 / 2 =
          ∫ t in Set.Ioc ε 1,
            (prawitzKernelK2 t *
              Complex.exp (-Complex.I * (c : ℂ) * (t : ℂ) * (H : ℂ)) *
              marginalCharFun P (c * t) ^ n).re := by
      dsimp [B]
      have hint_b := integrableOn_beurling_integrand (rawSumLaw P n) hε0 c H
      have hre_comm :
          (∫ t in Set.Ioc ε 1,
              (prawitzKernelK t *
                Complex.exp (-Complex.I * (c : ℂ) * (t : ℂ) * (H : ℂ)) *
                MeasureTheory.charFun (rawSumLaw P n) (c * t)).re) =
            (∫ t in Set.Ioc ε 1,
              prawitzKernelK t *
                Complex.exp (-Complex.I * (c : ℂ) * (t : ℂ) * (H : ℂ)) *
                MeasureTheory.charFun (rawSumLaw P n) (c * t)).re := by
        simpa only [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hint_b
      rw [← hre_comm, ← integral_const_mul]
      have hcongr :
          (∫ t in Set.Ioc ε 1,
              2 * (prawitzKernelK t *
                Complex.exp (-Complex.I * (c : ℂ) * (t : ℂ) * (H : ℂ)) *
                MeasureTheory.charFun (rawSumLaw P n) (c * t)).re) =
            ∫ t in Set.Ioc ε 1,
              (prawitzKernelK2 t *
                Complex.exp (-Complex.I * (c : ℂ) * (t : ℂ) * (H : ℂ)) *
                marginalCharFun P (c * t) ^ n).re := by
        refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
        rw [charFun_rawSumLaw]
        unfold prawitzKernelK2
        set z : ℂ := prawitzKernelK t *
          Complex.exp (-Complex.I * (c : ℂ) * (t : ℂ) * (H : ℂ)) *
          marginalCharFun P (c * t) ^ n
        have hmul2 :
            (2 : ℂ) * prawitzKernelK t *
                Complex.exp (-Complex.I * (c : ℂ) * (t : ℂ) * (H : ℂ)) *
                marginalCharFun P (c * t) ^ n = (2 : ℂ) * z := by
          dsimp [z]; ring
        rw [hmul2]
        simp [Complex.mul_re]
      linarith
    let f_beurl : ℝ → ℝ := fun t =>
      (prawitzKernelK2 t *
        Complex.exp (-Complex.I * (c : ℂ) * (t : ℂ) * (H : ℂ)) *
        marginalCharFun P (c * t) ^ n).re
    have hf_beurl_int : IntegrableOn f_beurl (Set.Ioc ε 1) := by
      have hint_b := (integrableOn_beurling_integrand (rawSumLaw P n) hε0 c H)
      have hre := Complex.reCLM.integrable_comp hint_b
      refine IntegrableOn.congr_fun (hre.const_mul 2) (fun t _ => ?_) measurableSet_Ioc
      dsimp [f_beurl]
      rw [charFun_rawSumLaw]
      unfold prawitzKernelK2
      set z : ℂ := prawitzKernelK t *
        Complex.exp (-Complex.I * (c : ℂ) * (t : ℂ) * (H : ℂ)) *
        marginalCharFun P (c * t) ^ n
      have hmul2 :
          (2 : ℂ) * prawitzKernelK t *
              Complex.exp (-Complex.I * (c : ℂ) * (t : ℂ) * (H : ℂ)) *
              marginalCharFun P (c * t) ^ n = (2 : ℂ) * z := by
        dsimp [z]; ring
      rw [hmul2]
      simp [Complex.mul_re]
    have hdisj_Ioc : ∀ {u v w : ℝ}, Disjoint (Set.Ioc u v) (Set.Ioc v w) := fun {_ _ _} =>
      Set.disjoint_left.mpr fun _ ht1 ht2 => not_lt_of_ge ht1.2 ht2.1
    have hB_split :
        (∫ t in Set.Ioc ε 1, f_beurl t) =
          (∫ t in Set.Ioc ε τ, f_beurl t) + ∫ t in Set.Ioc τ 1, f_beurl t := by
      have hunion : Set.Ioc ε 1 = Set.Ioc ε τ ∪ Set.Ioc τ 1 :=
        (Set.Ioc_union_Ioc_eq_Ioc hετ.le hτ.2).symm
      rw [hunion]
      exact setIntegral_union hdisj_Ioc measurableSet_Ioc
        (hf_beurl_int.mono_set (Set.Ioc_subset_Ioc_right hτ.2))
        (hf_beurl_int.mono_set (Set.Ioc_subset_Ioc_left hετ.le))
    have hphi_split :
        (∫ t in Set.Ioi (0 : ℝ), g_gp t) =
          (∫ t in Set.Ioc 0 ε, g_gp t) +
            (∫ t in Set.Ioc ε τ, g_gp t) +
            ∫ t in Set.Ioi τ, g_gp t := by
      have hu1 : Set.Ioi (0 : ℝ) = Set.Ioc 0 τ ∪ Set.Ioi τ :=
        (Set.Ioc_union_Ioi_eq_Ioi hτ.1.le).symm
      have hu2 : Set.Ioc (0 : ℝ) τ = Set.Ioc 0 ε ∪ Set.Ioc ε τ :=
        (Set.Ioc_union_Ioc_eq_Ioc hε0.le hετ.le).symm
      have hs1 :
          (∫ t in Set.Ioi (0 : ℝ), g_gp t) =
            (∫ t in Set.Ioc 0 τ, g_gp t) + ∫ t in Set.Ioi τ, g_gp t := by
        rw [hu1]
        exact setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          (hg_gp_int.mono_set Set.Ioc_subset_Ioi_self)
          (hg_gp_int.mono_set (Set.Ioi_subset_Ioi hτ.1.le))
      have hs2 :
          (∫ t in Set.Ioc (0 : ℝ) τ, g_gp t) =
            (∫ t in Set.Ioc 0 ε, g_gp t) + ∫ t in Set.Ioc ε τ, g_gp t := by
        rw [hu2]
        exact setIntegral_union hdisj_Ioc measurableSet_Ioc
          (hg_gp_int.mono_set Set.Ioc_subset_Ioi_self)
          (hg_gp_int.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hε0.le)))
      linarith
    have hlow_diff :
        (∫ t in Set.Ioc ε τ, f_beurl t) - (∫ t in Set.Ioc ε τ, g_gp t) ≤
          (∫ t in Set.Ioc 0 τ,
              ‖prawitzKernelK2 t‖ *
                ‖marginalCharFun P (c * t) ^ n -
                  (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ)‖) +
            ∫ t in Set.Ioc 0 τ,
              ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ *
                Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) := by
      have hf_ετ : IntegrableOn f_beurl (Set.Ioc ε τ) :=
        hf_beurl_int.mono_set (Set.Ioc_subset_Ioc_right hτ.2)
      have hg_ετ : IntegrableOn g_gp (Set.Ioc ε τ) :=
        hg_gp_int.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hε0.le))
      have hint1 := hP.integrableOn_prawitzTerm1 n hc hτ
      have hint3 := integrableOn_prawitzTerm3 n c hτ
      rw [← integral_sub hf_ετ hg_ετ]
      calc
        (∫ t in Set.Ioc ε τ, (f_beurl t - g_gp t)) ≤
            ∫ t in Set.Ioc ε τ,
              (‖prawitzKernelK2 t‖ *
                  ‖marginalCharFun P (c * t) ^ n -
                    (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ)‖ +
                ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ *
                  Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2)) := by
          refine setIntegral_mono_on (hf_ετ.sub hg_ετ)
            ((hint1.add hint3).mono_set (Set.Ioc_subset_Ioc_left hε0.le))
            measurableSet_Ioc fun t ht => ?_
          have ht0 : 0 < t := hε0.trans ht.1
          have hg_re :
              g_gp t =
                (Complex.I / ((Real.pi * t : ℝ) : ℂ) *
                  Complex.exp (-Complex.I * (c : ℂ) * (t : ℂ) * (H : ℂ)) *
                  (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ)).re := by
            dsimp [g_gp]
            have hexp :
                Complex.exp (-Complex.I * (c : ℂ) * (t : ℂ) * (H : ℂ)) =
                  (Real.cos (c * t * H) : ℂ) - Complex.I * (Real.sin (c * t * H) : ℂ) := by
              have harg : -Complex.I * (c : ℂ) * (t : ℂ) * (H : ℂ) =
                  ((-c * t * H : ℝ) : ℂ) * Complex.I := by push_cast; ring
              rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
              have hneg : -c * t * H = -(c * t * H) := by ring
              rw [hneg, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
              ring
            have hIdiv :
                Complex.I / ((Real.pi * t : ℝ) : ℂ) =
                  Complex.I * (((1 / (Real.pi * t) : ℝ) : ℂ)) := by
              rw [div_eq_mul_inv, ← Complex.ofReal_inv, one_div]
            rw [hexp, hIdiv]
            let a_re : ℝ :=
              1 / Real.pi * (Real.sin (c * t * H) / t * Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2))
            let a_im : ℝ :=
              1 / (Real.pi * t) * Real.cos (c * t * H) * Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2)
            have ha_re :
                (a_re : ℂ) =
                  1 / (Real.pi : ℂ) *
                    ((Real.sin (c * t * H) : ℂ) / (t : ℂ) *
                      (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ)) := by
              dsimp [a_re]; push_cast; rfl
            have ha_im :
                (a_im : ℂ) =
                  1 / ((Real.pi : ℂ) * (t : ℂ)) * (Real.cos (c * t * H) : ℂ) *
                    (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ) := by
              dsimp [a_im]; push_cast; rfl
            have h1div :
                (((1 / (Real.pi * t) : ℝ) : ℂ)) = 1 / ((Real.pi : ℂ) * (t : ℂ)) := by
              push_cast; rfl
            have hprod :
                Complex.I * (((1 / (Real.pi * t) : ℝ) : ℂ)) *
                    ((Real.cos (c * t * H) : ℂ) - Complex.I * (Real.sin (c * t * H) : ℂ)) *
                    (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ) =
                  (a_re : ℂ) + Complex.I * (a_im : ℂ) := by
              rw [h1div, ha_re, ha_im]
              have hI_rot :
                  Complex.I * ((Real.cos (c * t * H) : ℂ) - Complex.I * (Real.sin (c * t * H) : ℂ)) =
                    (Real.sin (c * t * H) : ℂ) + Complex.I * (Real.cos (c * t * H) : ℂ) := by
                linear_combination -(Real.sin (c * t * H) : ℂ) * Complex.I_sq
              calc
                Complex.I * (1 / ((Real.pi : ℂ) * (t : ℂ))) *
                    ((Real.cos (c * t * H) : ℂ) - Complex.I * (Real.sin (c * t * H) : ℂ)) *
                    (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ) =
                  (1 / ((Real.pi : ℂ) * (t : ℂ))) *
                    (Complex.I * ((Real.cos (c * t * H) : ℂ) - Complex.I * (Real.sin (c * t * H) : ℂ))) *
                    (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ) := by ring
                _ = (1 / ((Real.pi : ℂ) * (t : ℂ))) *
                    ((Real.sin (c * t * H) : ℂ) + Complex.I * (Real.cos (c * t * H) : ℂ)) *
                    (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ) := by rw [hI_rot]
                _ = 1 / (Real.pi : ℂ) *
                    ((Real.sin (c * t * H) : ℂ) / (t : ℂ) *
                      (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ)) +
                    Complex.I * (1 / ((Real.pi : ℂ) * (t : ℂ)) * (Real.cos (c * t * H) : ℂ) *
                      (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ)) := by
                  simp only [div_eq_mul_inv, mul_inv, one_mul]
                  ring
            rw [hprod]
            simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
            rfl
          dsimp [f_beurl]
          rw [hg_re, ← Complex.sub_re]
          have hsplit_c :
              prawitzKernelK2 t *
                  Complex.exp (-Complex.I * (c : ℂ) * (t : ℂ) * (H : ℂ)) *
                  marginalCharFun P (c * t) ^ n -
                Complex.I / ((Real.pi * t : ℝ) : ℂ) *
                  Complex.exp (-Complex.I * (c : ℂ) * (t : ℂ) * (H : ℂ)) *
                  (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ) =
              prawitzKernelK2 t *
                  Complex.exp (-Complex.I * (c : ℂ) * (t : ℂ) * (H : ℂ)) *
                  (marginalCharFun P (c * t) ^ n -
                    (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ)) +
                (prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)) *
                  Complex.exp (-Complex.I * (c : ℂ) * (t : ℂ) * (H : ℂ)) *
                  (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ) := by
            ring
          rw [hsplit_c]
          have hexp_norm : ‖Complex.exp (-Complex.I * (c : ℂ) * (t : ℂ) * (H : ℂ))‖ = 1 := by
            have harg : -Complex.I * (c : ℂ) * (t : ℂ) * (H : ℂ) =
                ((-c * t * H : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [harg, Complex.norm_exp_ofReal_mul_I]
          calc
            (prawitzKernelK2 t *
                  Complex.exp (-Complex.I * (c : ℂ) * (t : ℂ) * (H : ℂ)) *
                  (marginalCharFun P (c * t) ^ n -
                    (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ)) +
                (prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)) *
                  Complex.exp (-Complex.I * (c : ℂ) * (t : ℂ) * (H : ℂ)) *
                  (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ)).re ≤
              ‖prawitzKernelK2 t *
                  Complex.exp (-Complex.I * (c : ℂ) * (t : ℂ) * (H : ℂ)) *
                  (marginalCharFun P (c * t) ^ n -
                    (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ)) +
                (prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)) *
                  Complex.exp (-Complex.I * (c : ℂ) * (t : ℂ) * (H : ℂ)) *
                  (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ)‖ := Complex.re_le_norm _
            _ ≤ ‖prawitzKernelK2 t‖ *
                  ‖marginalCharFun P (c * t) ^ n -
                    (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ)‖ +
                ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ *
                  Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) := by
              refine (norm_add_le _ _).trans ?_
              rw [norm_mul, norm_mul, norm_mul, norm_mul, hexp_norm, mul_one, mul_one,
                Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        _ ≤ ∫ t in Set.Ioc 0 τ,
              (‖prawitzKernelK2 t‖ *
                  ‖marginalCharFun P (c * t) ^ n -
                    (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ)‖ +
                ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ *
                  Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2)) :=
          setIntegral_mono_set (hint1.add hint3)
            (Eventually.of_forall fun _ =>
              add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le))
            (Eventually.of_forall fun _ ht => Set.Ioc_subset_Ioc_left hε0.le ht)
        _ = (∫ t in Set.Ioc 0 τ,
              ‖prawitzKernelK2 t‖ *
                ‖marginalCharFun P (c * t) ^ n -
                  (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ)‖) +
            ∫ t in Set.Ioc 0 τ,
              ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ *
                Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) :=
          integral_add hint1 hint3
    have hhigh_beurl :
        (∫ t in Set.Ioc τ 1, f_beurl t) ≤
          ∫ t in Set.Ioc τ 1, ‖prawitzKernelK2 t‖ * ‖marginalCharFun P (c * t)‖ ^ n := by
      refine setIntegral_mono_on
        (hf_beurl_int.mono_set (Set.Ioc_subset_Ioc_left hετ.le))
        (integrableOn_prawitzTerm2 P n c hτ) measurableSet_Ioc fun t _ => ?_
      dsimp [f_beurl]
      have hexp_norm : ‖Complex.exp (-Complex.I * (c : ℂ) * (t : ℂ) * (H : ℂ))‖ = 1 := by
        have harg : -Complex.I * (c : ℂ) * (t : ℂ) * (H : ℂ) =
            ((-c * t * H : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      calc
        (prawitzKernelK2 t *
            Complex.exp (-Complex.I * (c : ℂ) * (t : ℂ) * (H : ℂ)) *
            marginalCharFun P (c * t) ^ n).re ≤
          ‖prawitzKernelK2 t *
            Complex.exp (-Complex.I * (c : ℂ) * (t : ℂ) * (H : ℂ)) *
            marginalCharFun P (c * t) ^ n‖ := Complex.re_le_norm _
        _ = ‖prawitzKernelK2 t‖ * ‖marginalCharFun P (c * t)‖ ^ n := by
          rw [norm_mul, norm_mul, hexp_norm, mul_one, norm_pow]
    have htail_gp :
        -(∫ t in Set.Ioi τ, g_gp t) ≤
          expIntegralE1 ((n : ℝ) * c ^ 2 * τ ^ 2 / 2) / (2 * Real.pi) := by
      have hk_pos : 0 < (n : ℝ) * c ^ 2 / 2 := by
        have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        positivity
      rw [← integral_neg]
      calc
        (∫ t in Set.Ioi τ, -g_gp t) ≤
            ∫ t in Set.Ioi τ,
              (1 / Real.pi) * (Real.exp (-((n : ℝ) * c ^ 2 / 2) * t ^ 2) / t) := by
          refine setIntegral_mono_on
            (hg_gp_int.mono_set (Set.Ioi_subset_Ioi hτ.1.le)).neg
            ((integrableOn_exp_neg_sq_div_id hk_pos hτ.1).const_mul (1 / Real.pi))
            measurableSet_Ioi fun t ht => ?_
          have ht_pos : 0 < t := hτ.1.trans ht
          dsimp [g_gp]
          have hsin : -Real.sin (c * t * H) ≤ 1 := by
            linarith [Real.neg_one_le_sin (c * t * H)]
          have hexp_arg : -((n : ℝ) * c ^ 2 / 2) * t ^ 2 = -(n : ℝ) * c ^ 2 * t ^ 2 / 2 := by ring
          rw [hexp_arg]
          have h1 : -(Real.sin (c * t * H) / t * Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2)) ≤
              Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) / t := by
            have hrew1 :
                -(Real.sin (c * t * H) / t * Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2)) =
                  (-Real.sin (c * t * H)) * (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) / t) := by
              ring
            rw [hrew1]
            exact mul_le_of_le_one_left (div_nonneg (Real.exp_pos _).le ht_pos.le) hsin
          have hrew2 :
              -(1 / Real.pi * (Real.sin (c * t * H) / t * Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2))) =
                (1 / Real.pi) *
                  (-(Real.sin (c * t * H) / t * Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2))) := by
            ring
          rw [hrew2]
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (1 / Real.pi) * (expIntegralE1 (((n : ℝ) * c ^ 2 / 2) * τ ^ 2) / 2) := by
          rw [integral_const_mul, integral_Ioi_exp_neg_sq_div_id hk_pos hτ.1]
        _ = expIntegralE1 ((n : ℝ) * c ^ 2 * τ ^ 2 / 2) / (2 * Real.pi) := by
          have harg : ((n : ℝ) * c ^ 2 / 2) * τ ^ 2 = (n : ℝ) * c ^ 2 * τ ^ 2 / 2 := by ring
          rw [harg]
          ring
    unfold prawitzFourTermBound
    linarith [hphi_eq, hB_re, hB_split, hphi_split, hlow_diff, hhigh_beurl, htail_gp]
  have htend_small :
      Tendsto (fun ε : ℝ => ∫ t in Set.Ioc 0 ε, g_gp t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine squeeze_zero_norm' ?_
      (by
        have h0 : Tendsto (fun ε : ℝ => (c * |H| / Real.pi) * ε) (nhds 0)
            (nhds ((c * |H| / Real.pi) * 0)) :=
          tendsto_id.const_mul (c * |H| / Real.pi)
        rw [mul_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : 0 < ε := hε
    rw [Real.norm_eq_abs]
    calc
      |∫ t in Set.Ioc 0 ε, g_gp t| ≤ ∫ t in Set.Ioc 0 ε, |g_gp t| := by
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (μ := volume.restrict (Set.Ioc 0 ε)) g_gp)
      _ ≤ ∫ _ in Set.Ioc 0 ε, (c * |H| / Real.pi) := by
        refine setIntegral_mono_on
          (hg_gp_int.mono_set Set.Ioc_subset_Ioi_self).abs
          (integrableOn_const (by simp)) measurableSet_Ioc fun t ht => ?_
        dsimp [g_gp]
        rw [abs_mul, abs_div, abs_one, abs_of_pos Real.pi_pos, abs_mul, abs_div,
          abs_of_pos ht.1, abs_of_pos (Real.exp_pos _)]
        have hsin : |Real.sin (c * t * H)| / t ≤ c * |H| := by
          rw [div_le_iff₀ ht.1]
          calc
            |Real.sin (c * t * H)| ≤ |c * t * H| := Real.abs_sin_le_abs
            _ = c * |H| * t := by
              rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_pos ht.1]; ring
        have hexp : Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have hnn : 0 ≤ (n : ℝ) * c ^ 2 * t ^ 2 := by positivity
          linarith
        calc
          1 / Real.pi * (|Real.sin (c * t * H)| / t * Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2)) ≤
              1 / Real.pi * (c * |H| * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hsin hexp (Real.exp_pos _).le (by positivity)) (by positivity)
          _ = c * |H| / Real.pi := by ring
      _ = (c * |H| / Real.pi) * ε := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
          ENNReal.toReal_ofReal hε0.le, smul_eq_mul, mul_comm]
  have hlim_le : L - gaussianCDF x ≤ prawitzFourTermBound P n c τ := by
    have ht1 : Tendsto (fun ε => B ε - gaussianCDF x) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (L - gaussianCDF x)) := hL_tendsto.sub tendsto_const_nhds
    have ht2 : Tendsto (fun ε => prawitzFourTermBound P n c τ - ∫ t in Set.Ioc 0 ε, g_gp t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (prawitzFourTermBound P n c τ - 0)) :=
      tendsto_const_nhds.sub htend_small
    rw [sub_zero] at ht2
    exact le_of_tendsto_of_tendsto ht1 ht2 hbound_ev
  rw [closedCDF_normalizedSumLaw_eq_rawSumLaw P hn x]
  dsimp [H] at hL_ge
  linarith

end BerryEsseen
