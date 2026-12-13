module

public import Proof.SevenNormalCurve

@[expose] public section

/-! Derivatives of the standardized displacement with fixed binomial threshold. -/

noncomputable section
namespace Zolotarev.Seven.Direct

open MeasureTheory Set Real BerryEsseen Comparison Phase Match Filter Bridge
open scoped Topology
variable {s x y r t : ℝ}

def band := Icc (0.14:ℝ) 0.86
variable (m : Model)

def freq (p : ℝ) := 1/√(variance m p)
def drift (p : ℝ) := (m.n-2*(m.n:ℝ)*p)/(2*variance m p)
def speed (p t : ℝ) := -(m.n:ℝ)*freq m p - drift m p * argument m p t
def accel (p t : ℝ) := 2*m.n*freq m p*drift m p +
  (m.n/variance m p+3*drift m p^2)*argument m p t

variable {p : ℝ}

lemma band_pos (hp : p ∈ band) : 0.12*m.n ≤ variance m p := by
  have he : 0.12 ≤ p*(1-p) := by nlinarith [hp.1,hp.2]
  rw [variance,mul_assoc,mul_comm (0.12:ℝ)]
  exact mul_le_mul_of_nonneg_left he (by positivity)

lemma size_bounds : (3:ℝ) ≤ m.n ∧ (m.n:ℝ) ≤ 18 := by
  exact_mod_cast And.intro m.lo m.hi

lemma band_time (hp : p ∈ band) : 0 < variance m p := by
  linarith only [band_pos m hp,(size_bounds m).1]

lemma band_bounds (hp : p ∈ band) :
    0 < freq m p ∧ freq m p ≤ 1.67 ∧ |drift m p| ≤ 3 ∧ m.n/variance m p ≤ 9 ∧
    (m.n:ℝ)*freq m p ≤ 13 := by
  have ht := band_time m hp
  have he := band_pos m hp
  obtain ⟨hl,hu⟩ := size_bounds m
  have hn : (0:ℝ) ≤ m.n := Nat.cast_nonneg _
  have hr := Real.sqrt_pos_of_pos ht
  have hh : 0.6 ≤ √(variance m p) := le_sqrt_of_sq_le (by linarith)
  have hc : (m.n:ℝ) ≤ 13*√(variance m p) := by
    nlinarith only [Real.sq_sqrt ht.le,mul_le_mul_of_nonneg_right hu hn,hn,he,hr]
  rw [freq,drift,one_div_le (by positivity) (by norm_num),abs_le,
    le_div_iff₀ (by positivity),div_le_iff₀ (show 0 < 2*variance m p by positivity),div_le_iff₀ ht,
    mul_one_div,div_le_iff₀ hr]
  exact ⟨by positivity,by linarith,⟨by linarith [mul_le_mul_of_nonneg_left hp.2 hn],
    by linarith [mul_le_mul_of_nonneg_left hp.1 hn]⟩,by linarith,hc⟩

lemma time_diff (p : ℝ) : HasDerivAt (variance m) (m.n-2*(m.n:ℝ)*p) p := by
  convert ((hasDerivAt_id' p).const_mul (m.n:ℝ)).fun_mul ((hasDerivAt_id' p).const_sub 1) using 1
  · rfl
  · ring

lemma freq_diff (hp : p ∈ band) : HasDerivAt (freq m) (-freq m p * drift m p) p := by
  have ht := band_time m hp
  have hs := Real.sqrt_pos_of_pos ht
  unfold freq drift
  convert (hasDerivAt_const p (1:ℝ)).fun_div ((time_diff m p).sqrt ht.ne') hs.ne' using 1
  field_simp
  rw [Real.sq_sqrt ht.le]
  ring

lemma drift_diff (hp : p ∈ band) :
    HasDerivAt (drift m) (-(m.n:ℝ)/variance m p - 2*drift m p^2) p := by
  have ht := band_time m hp
  convert (((hasDerivAt_id' p).const_mul (2*(m.n:ℝ))).const_sub (m.n:ℝ)).fun_div
    ((time_diff m p).const_mul 2) (by positivity) using 1
  · rfl
  · unfold drift
    field_simp

lemma arg_diff (hp : p ∈ band) (t : ℝ) :
    HasDerivAt (fun u => argument m u t) (speed m p t) p := by
  have he : (fun u => argument m u t) = fun u => (t-m.n*u)*freq m u := by
    ext u; rw [argument,freq,mul_one_div]
  rw [he]
  convert (((hasDerivAt_id' p).const_mul (m.n:ℝ)).const_sub t).fun_mul (freq_diff m hp) using 1
  rw [speed,argument,← mul_one_div (t-m.n*p)]
  unfold freq
  ring

lemma speed_diff (hp : p ∈ band) (t : ℝ) :
    HasDerivAt (fun u => speed m u t) (accel m p t) p := by
  convert ((freq_diff m hp).const_mul (-(m.n:ℝ))).sub ((drift_diff m hp).fun_mul (arg_diff m hp t)) using 1
  · rfl
  · rw [accel,speed]
    ring

end Zolotarev.Seven.Direct
