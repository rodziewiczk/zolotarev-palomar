module

public import Proof.TwoRight

@[expose] public section

noncomputable section
namespace Zolotarev.Two
open MeasureTheory Set Real BerryEsseen Bridge Cut Truncation Match

namespace Cubic

def delta (p : ℝ) := 1-2*p
def k (b p : ℝ) := 1+delta p-b^3/2
def affine (b p : ℝ) := 1.208+1.4*b+0.9*delta p
def M (b p x : ℝ) := 1.5*b-x/2+k b p/x^2
def A (b p x : ℝ) := 1.5*b^2-x^2/4+2*k b p/x
def L (b p x : ℝ) := A b p x - 0.75*b^2
def Q (b p x : ℝ) := 0.75*b-M b p x
def testC (b p x r : ℝ) := r*(A b p x+M b p x*r+r^2/4)
def cutoff (b p x r : ℝ) := min 1 (testC b p x r/(2*p))

structure Good (b p x : ℝ) : Prop where
  range : b ∈ Icc (0.28:ℝ) 1.04
  pos : 0 < p
  half : p ≤ 1/2
  xp : 0 < x
  coef : 0.28 ≤ A b p x
  tilt : -0.52*delta p ≤ M b p x
  floor : -0.35 ≤ M b p x

variable {b p x : ℝ}

lemma Good.k_pos (h : Good b p x) : 0 ≤ k b p := by
  obtain ⟨hl,hu⟩ := h.range
  rw [k,delta]
  linarith only [h.half,pow_le_pow_left₀ (by linarith : 0 ≤ b) hu 3]

lemma Good.increasing (h : Good b p x) : MonotoneOn (testC b p x) (Ici 0) := by
  intro r hr s hs hrs
  have hh : 0 ≤ r+s := add_nonneg (mem_Ici.mp hr) (mem_Ici.mp hs)
  have he : 0 ≤ A b p x + M b p x*(r+s) + (r^2+r*s+s^2)/4 := by
    linarith only [h.coef,mul_le_mul_of_nonneg_right h.floor hh,
      sq_nonneg (r-s),sq_nonneg (r+s-14/15)]
  unfold testC
  linarith only [mul_nonneg (sub_nonneg.mpr hrs) he]

lemma Good.test_ok (h : Good b p x) : Test (cutoff b p x) := by
  constructor
  · unfold cutoff testC; fun_prop
  · intro r hr
    refine ⟨le_min zero_le_one (div_nonneg ?_ (by linarith [h.pos])), min_le_left _ _⟩
    have hh := h.increasing (mem_Ici.mpr le_rfl) (mem_Ici.mpr hr) hr
    simpa [testC] using hh
  · intro r hr s hs hrs
    exact min_le_min le_rfl (div_le_div_of_nonneg_right (h.increasing hr hs hrs) (by linarith [h.pos]))

lemma Good.on_left (h : Good b p x) {r : ℝ} :
    b^3/4+L b p x*(-r)+Q b p x*(-r)^2 ≤
      (b+r)^3/4+2*(0-p)*cutoff b p x r := by
  have hu : cutoff b p x r ≤ testC b p x r/(2*p) := min_le_right _ _
  rw [le_div_iff₀ (by linarith [h.pos]),testC] at hu
  rw [L,Q]
  linarith only [hu]

lemma Good.uncapped (h : Good b p x) {r : ℝ} (hr : 0 ≤ r) :
    b^3/4+L b p x*r+Q b p x*r^2 ≤
      |r-b|^3/4+2*(1-p)*(testC b p x r/(2*p)) := by
  have hs : 0 ≤ delta p := by rw [delta]; linarith [h.half]
  have ha : 0.52*r ≤ A b p x + r^2/4 := by
    linarith only [h.coef,sq_nonneg (r-1.04)]
  have he : 0 ≤ delta p*(A b p x+r^2/4)+M b p x*r := by
    linarith only [mul_le_mul_of_nonneg_left ha hs,mul_le_mul_of_nonneg_right h.tilt hr]
  have hu : -(r-b)^3 ≤ |r-b|^3 := by rw [← abs_pow];exact neg_le_abs _
  have hp := h.pos
  have ht := mul_nonneg hr he
  unfold delta at ht
  rw [L,Q,testC]
  field_simp
  linarith only [ht,mul_le_mul_of_nonneg_left hu hp.le]

lemma Good.capped (h : Good b p x) {r : ℝ} (hr : 0 ≤ r) :
    b^3/4+L b p x*r+Q b p x*r^2 ≤ |r-b|^3/4+2*(1-p)*1 := by
  have hp := h.xp
  have hh := h.k_pos
  have he : (r-b)^3 ≤ |r-b|^3 := by rw [← abs_pow];exact le_abs_self _
  have ht := mul_nonneg (sq_nonneg (r-x)) (show 0 ≤ r*x^2/4+k b p by positivity)
  unfold L Q A M
  unfold k delta at ht ⊢
  field_simp
  linarith only [ht,mul_le_mul_of_nonneg_right he (sq_nonneg x)]

end Cubic

end Zolotarev.Two
