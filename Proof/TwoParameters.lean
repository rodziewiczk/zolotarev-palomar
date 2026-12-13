module

public import Proof.TwoWindow

@[expose] public section

noncomputable section
namespace Zolotarev.Two
open MeasureTheory Set Real BerryEsseen Bridge Cut

def K (b : ℝ) := cost*R b^3
def a (t : ℝ) := (1+t)/2
def emin (t k : ℝ) := k*t*(3-t^2)
def emax (t : ℝ) := 0.252*t*(3+4*t^2)
def kmin (t : ℝ) := (1+1.5*t^2)/4
def cterm (t : ℝ) := 1-6*t^2-2*t^3+t^4
def d (t k : ℝ) := k*cterm t/2 + a t*t/2
def testPoly (t k y : ℝ) := a t*y + emin t k*y*(y-1)
def cap (t k y : ℝ) := min 1 (testPoly t k y)
def weight (y : ℝ) := (2+y^2)/3

structure Params (t k : ℝ) : Prop where
  range : t ∈ Icc (0:ℝ) 0.27
  lower : kmin t ≤ k
  upper : emin t k ≤ emax t

variable {b t k : ℝ}

lemma unit (b : ℝ) : R b^2 * (1-u b^2) = 1 := by
  rw [radius]
  linarith only [u_sq b]

lemma Params.of_b (hb : b ∈ Icc (0:ℝ) 0.28) : Params (u b) (K b) := by
  obtain ⟨hl,hu⟩ := u_small hb
  have ht := pow_le_pow_left₀ hl hu 2
  have hr := rmin b
  have hs : R b^3*(1-1.5*u b^2) ≤ 1 := by
    linarith only [congrArg (fun z : ℝ => z*R b) (unit b),
      mul_nonneg (sq_nonneg (R b-1)) (show 0 ≤ R b+2 by linarith)]
  refine ⟨⟨hl,hu⟩,?_,?_⟩
  · have hh : R b^3 ≥ 1+1.5*u b^2 := by
      have hh' : 1+u b^2 ≤ R b^2 := by nlinarith [unit b, mul_nonneg (sq_nonneg (u b)) (show 0 ≤ R b^2-1 by nlinarith)]
      linarith only [hh',mul_nonneg (sq_nonneg (R b-1)) (show 0 ≤ R b+1/2 by linarith)]
    rw [kmin,K]
    linarith [mul_le_mul_of_nonneg_right cost_min (pow_nonneg (rpos b).le 3),sq_nonneg (u b)]
  · have he : 3-u b^2 ≤ (3+4*u b^2)*(1-1.5*u b^2) := by
      linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg (u b)),sq_nonneg (u b)]
    have hk : R b^3*(3-u b^2) ≤ 3+4*u b^2 := by
      linarith only [mul_le_mul_of_nonneg_left he (pow_nonneg (rpos b).le 3),
        mul_le_mul_of_nonneg_left hs (show 0 ≤ 3+4*u b^2 by positivity)]
    rw [emin,emax,K]
    have hn : 0 ≤ R b^3 * (3-u b^2) := mul_nonneg (pow_nonneg (rpos b).le 3) (by linarith)
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul cost_max hk hn (by norm_num)) hl]

lemma Params.e (h : Params t k) : t/4 ≤ emin t k ∧ emin t k ≤ 1/4 := by
  obtain ⟨hl,hu⟩ := h.range
  have ht := pow_le_pow_left₀ hl hu 2
  constructor
  · have hk : 1/4 ≤ k := by have := h.lower;unfold kmin at this;nlinarith
    rw [emin]
    linarith only [mul_le_mul_of_nonneg_right hk (show 0 ≤ t*(3-t^2) from mul_nonneg hl (by linarith)),
      mul_le_mul_of_nonneg_left ht hl,hl]
  · apply h.upper.trans
    unfold emax
    linarith only [mul_le_mul_of_nonneg_left ht hl,hu]

lemma Params.admissible (h : Params t k) {s : ℝ} (hs : 0 < s) :
    Test (fun r => cap t k (r/s)) := by
  obtain ⟨hl,hu⟩ := h.range
  have he : 0 ≤ emin t k := by linarith [h.e.1]
  have hae : 0 ≤ a t - emin t k := by rw [a];linarith [h.e.2]
  constructor
  · unfold cap testPoly;fun_prop
  · intro r hr
    have hh := div_nonneg hr hs.le
    refine ⟨le_min zero_le_one ?_,min_le_left _ _⟩
    rw [testPoly]
    linarith only [mul_nonneg hae hh,mul_nonneg he (sq_nonneg (r/s))]
  · intro x hx y _ hy
    apply min_le_min le_rfl
    have hx' := div_nonneg (mem_Ici.mp hx) hs.le
    have hh := div_le_div_of_nonneg_right hy hs.le
    unfold testPoly
    linarith only [mul_le_mul_of_nonneg_left hh hae,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx' hh 2) he]

end Zolotarev.Two
