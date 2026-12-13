module

public import Proof.ShortTotals

@[expose] public section

/-! Interpretation of the integer price checks. -/

noncomputable section
namespace Zolotarev.Short.Grid

open MeasureTheory Match Frequency Band Set Real BerryEsseen
open Seven.FP Seven.Tariff Seven.Comparison

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {H s x a b : ℝ} {i j v w k N d : ℕ}


lemma divide {p q t : ℕ} (hn : 0 < N)
    (h : p*t ≤ q*6*N*M) : p*(val t/(↑(6*N:ℕ):ℝ)) ≤ q := by
  have hh : (p:ℝ)*t ≤ q*6*N*M := by exact_mod_cast h
  unfold val
  have := mp
  push_cast
  field_simp
  linarith

lemma three (hm : Standard μ) (H : ℝ)
    (hc : check3 v w N = true) (hv : Dn (r μ ^ 2) v) (hw : Up (r μ ^ 2) w) :
    0.075 ≤ marginThree μ H := by
  rw [check3,decide_eq_true_iff] at hc
  have ht := total_bound hm H true hv hw (show Up 0.06 600000000 by norm_num [Up,val,M])
    (fun _ => rfl) hc.1
  have hz := divide hc.1 hc.2
  norm_num only [Nat.cast_ofNat] at hz
  have hr : √(3:ℝ) ≤ 1.732051 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hd := mul_le_mul ht hr (sqrt_nonneg 3) (div_nonneg (nn _) (by positivity))
  simp only [lowValue,highValue,ite_true] at hd
  rw [marginThree,Three.lowConstant,mul_comm (√(3:ℝ))]
  linarith only [hd,hz]

lemma four {A B : ℕ} (hm : Standard μ) (H : ℝ)
    (hc : check4 v w d N A B = true) (hv : Dn (r μ ^ 2) v) (hw : Up (r μ ^ 2) w)
    (hA : A ≤ 39508) :
    (A:ℝ)/100000 ≤ Band.margin lower upper (Fourier.k μ H) (F μ) (T μ) (L μ) 0.39508 (val d) ∧
    Band.cap upper (Fourier.k μ H) (F μ) (T μ) (L μ) (val d) ≤ ((B:ℝ)/1000)^2 := by
  rw [check4,decide_eq_true_iff] at hc
  have ha : Up (val d) d := ⟨nn _,le_rfl⟩
  have ht := total_bound hm H false hv hw ha (by simp) hc.1
  have hu := integral_high hm H false true hv hw ha hc.1
  have h₁ := divide hc.1 hc.2.1
  have h₂ := divide hc.1 hc.2.2
  rw [Nat.cast_sub hA] at h₁
  norm_num only [Nat.cast_ofNat,Nat.cast_mul] at h₁ h₂ ht hu
  unfold extra at h₂
  simp only [lowValue,highValue,Bool.false_eq_true,ite_true,ite_false] at ht hu
  rw [Band.margin,Band.cap]
  constructor
  · linarith only [ht,h₁]
  · linarith only [hu,h₂]

end Zolotarev.Short.Grid
