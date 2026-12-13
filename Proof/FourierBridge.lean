module

public import Proof.Zolotarev
public import Proof.ExtractedMajorant

@[expose] public section

/-!
Optional compatibility bridge to the closed half-line Fourier theorem
of the pinned BerryEsseen sources. The offline check prepares its
minimal dependencies in a temporary directory.
-/

noncomputable section
namespace Zolotarev.Fourier

open Set MeasureTheory ProbabilityTheory Match Phase BerryEsseen
open scoped Real

lemma fejer_pos {x : ℝ} (hx : 0 < x) :
    fejerW x = sineWeight x / x^2 := by
  rw [fejerW,ite_eq_right hx.ne',sineWeight,div_pow,div_pow,mul_pow,div_div]

lemma series_pos {x : ℝ} (hx : 0 < x) :
    beurlingMajorantM x = sineWeight x * (1/x^2 - 1/x + tail x) := by
  have he (n : ℕ) : fejerW (x + (n+1 : ℝ)) = sineWeight x * term x n := by
    have hh : x + ((n + 1 : ℤ) : ℝ) ≠ 0 := by
      push_cast
      positivity
    have ht := fejerW_add_intCast_of_ne (n+1 : ℤ) hh
    push_cast at ht
    rw [ht]
    unfold sineWeight term
    rw [← add_assoc,div_pow,← div_div,div_eq_mul_one_div]
  rw [beurlingMajorantM_eq_one_sub_mul_fejerW_add_tsum,fejer_pos hx,
    tsum_congr he,tsum_mul_left]
  unfold tail
  field_simp

theorem reflected (x : ℝ) : majorant x = beurlingMajorantM (-x) := by
  rcases lt_trichotomy 0 x with hx|hx|hx
  · rw [majorant,closed,ite_eq_left hx.le,gap,ite_eq_left hx,beurlingMajorantM_neg,
      series_pos hx,fejer_pos hx]
    ring
  · simp [← hx,majorant,closed,gap]
  · rw [majorant,closed,ite_eq_right (not_le.mpr hx),gap,ite_eq_right (not_lt.mpr hx.le),
      ite_eq_left hx,zero_add,series_pos (neg_pos.mpr hx)]

theorem pointwise (x : ℝ) :
    majorant x = 1 + 2 * (∫ s in Ioo (0:ℝ) 1,
      prawitzKernelK s * (Complex.exp (2*π*Complex.I*(s:ℂ)*(-x:ℝ)) - 1)).re := by
  rw [reflected,beurlingMajorantM_eq_fourier_integral]

def K (A H s : ℝ) :=
  2 * prawitzKernelK s * Complex.exp (-Complex.I * (A:ℂ) * (s:ℂ) * (H:ℂ))

def amplitude (μ : Measure ℝ) (n : ℕ) (A H s : ℝ) :=
  (K A H s * charFun μ (A*s)^n).re

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (hm : Standard μ)

lemma charSum (n : ℕ) (t : ℝ) :
    charFun ((iid μ n).map S) t = charFun μ t ^ n := by
  have hh := congrFun (charFun_map_sum_pi_eq_prod (fun _ : Fin n => μ)) t
  simpa [iid,Finset.prod_apply] using! hh

include hm in
theorem expectation (n : ℕ) (H : ℝ) {D : ℝ} (hD : 0 < D) :
    (∫ x, majorant ((H-S x)/D) ∂iid μ n) =
      1/2 + ∫ s in Ioo (0:ℝ) 1, amplitude μ n (2*π/D) H s := by
  let A := 2*π/D
  have hA : 0 < A := by unfold A; positivity
  have hi : Integrable (fun x : ℝ => x) ((iid μ n).map S) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable
      measurable_S.aemeasurable).mpr ((iid_memLp hm n).integrable (by norm_num))
  have hs := integral_beurlingMajorantM_eq_fourier _ hi H hA
  have hu : Measurable (fun x => beurlingMajorantM (A * (x-H) / (2*π))) := by
    exact measurable_beurlingMajorantM.comp (by fun_prop)
  rw [integral_map measurable_S.aemeasurable hu.aestronglyMeasurable] at hs
  have he (x : ℝ) : majorant ((H-x)/D) = beurlingMajorantM (A*(x-H)/(2*π)) := by
    rw [reflected]
    congr 1
    unfold A
    field_simp
    ring
  simp_rw [he]
  rw [hs,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro s
  dsimp only
  rw [charSum]
  change 2 * _ = (K A H s * charFun μ (A*s)^n).re
  simp [K,mul_assoc]

include hm in
theorem amplitude_int (n : ℕ) (H : ℝ) {A : ℝ} (hA : 0 < A) :
    IntegrableOn (amplitude μ n A H) (Icc 0 1) := by
  have hi : Integrable (fun x : ℝ => x) ((iid μ n).map S) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable
      measurable_S.aemeasurable).mpr ((iid_memLp hm n).integrable (by norm_num))
  apply (integrableOn_Icc_iff_integrableOn_Ioo).mpr
  have he := (integrableOn_re_prawitzKernelK_mul_charFun _ hi H hA).const_mul 2
  refine IntegrableOn.congr_fun he ?_ measurableSet_Ioo
  intro s _
  simp [amplitude,K,mul_assoc,charSum]

include hm in
theorem majorization (n : ℕ) (H : ℝ) {D : ℝ} (hD : 0 < D) :
    (iid μ n).real {x | S x ≤ H} ≤
      1/2 + ∫ s in Ioo (0:ℝ) 1, amplitude μ n (2*π/D) H s := by
  let Y (x : Fin n → ℝ) := (H-S x)/D
  have hy : Measurable Y := by unfold Y; fun_prop
  have he : {x | 0 ≤ Y x} = {x | S x ≤ H} := by
    ext x
    change 0 ≤ (H-S x)/D ↔ S x ≤ H
    rw [le_div_iff₀ hD,zero_mul,sub_nonneg]
  rw [← expectation hm n H hD,← he,← mean_closed hy]
  exact integral_mono (closed_int hy) ((closed_int hy).add (gap_int hy))
    (fun _ => le_add_of_nonneg_right (gap_bounds _).1)

include hm in
theorem phase_fourier {n : ℕ} (hn : 0 < n) (H : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    cFee μ n H *
      (max (2 * |Real.sin (π * (n * p μ + H*r μ))| - bFee μ n H lam * n * excess μ) 0)^2 ≤
    n * Real.sqrt n *
      (1/2 + (∫ s in Ioo (0:ℝ) 1, amplitude μ n (2*π/costScale μ lam) H s) -
        (iid μ n).real {x | S x ≤ H}) := by
  rw [← expectation hm n H (scale_pos hm hlam)]
  exact phase_price hm hn H hlam

open Band

def k (μ : Measure ℝ) (H : ℝ) := K (2*π*r μ) H

lemma split_band {f : ℝ → ℝ} (hf : IntegrableOn f (Icc 0 1)) :
    (∫ s in Ioo (0:ℝ) 1, f s) = (∫ s, f s ∂lower) + (∫ s, f s ∂upper) := by
  have he : lowInterval ∪ highInterval = Icc (0:ℝ) 1 :=
    Ico_union_Icc_eq_Icc (by norm_num) (by norm_num)
  have hd : Disjoint lowInterval highInterval :=
    Set.disjoint_left.mpr fun _ hl hu => (not_lt.mpr hu.1) hl.2
  rw [← integral_Icc_eq_integral_Ioo,← he]
  rw [← he] at hf
  exact setIntegral_union hd measurableSet_Icc (hf.mono_set subset_union_left)
    (hf.mono_set subset_union_right)

include hm in
theorem four_main (H : ℝ) :
    (iid μ 4).real {x | S x ≤ H} ≤ 1/2 + integralScore lower upper (k μ H) (G μ) := by
  have hr := hm.r_pos
  have hh := majorization hm 4 H (D := period μ) (one_div_pos.mpr hr)
  rw [show 2*π/period μ = 2*π*r μ by unfold period; field_simp,
    split_band (amplitude_int hm 4 H (by positivity))] at hh
  have he : amplitude μ 4 (2*π*r μ) H = fun s => score (k μ H s) (G μ s) := by
    funext s
    unfold amplitude score k G y
    rw [show 2*π*s*r μ = 2*π*r μ*s by ring]
  rw [he] at hh
  exact hh

include hm in
theorem four_localize {Φ H : ℝ}
    (hp : p μ ∈ Icc (0.324:ℝ) 0.49) (hu : -(H*r μ) ∈ Icc (0:ℝ) 0.58)
    (hd : excess μ ≤ 0.11)
    (hbad : 0.39508*ρ μ ≤ 2*((iid μ 4).real {x | S x ≤ H} - Φ))
    (h₁ : Prices μ (k μ H) 0.39508 0.11 0.10 1.09)
    (h₂ : p μ ∈ Icc (0.35:ℝ) 0.39 → excess μ ≤ 0.055 →
      Prices μ (k μ H) 0.39508 0.055 0.126 1.01)
    (hc : Joint.First (U μ (k μ H) 0.39508 Φ) (V μ (k μ H) 0.39508 Φ) (p μ) (-(H*r μ)))
    (hc' : Joint.Second (U μ (k μ H) 0.39508 Φ) (V μ (k μ H) 0.39508 Φ) (p μ) (-(H*r μ))) :
    p μ ∈ Ioo (0.355:ℝ) 0.365 ∧ H*r μ ∈ Ioo (-0.45:ℝ) (-0.40) ∧ excess μ < 0.01 :=
  Band.four_localize hm hp hu hd hbad (four_main hm H) h₁ h₂ hc hc'

end Zolotarev.Fourier
