module

public import Proof.SevenPrices
public import Proof.Zolotarev.SineFloor

@[expose] public section

/-!
The phase loss puts the binomial threshold in a short neighborhood of
an integer. Only the two neighbors of the central index need testing.
-/

noncomputable section
namespace Zolotarev.Seven

open Real Set

def PhaseBound (U N t : ℝ) :=
  0.155*N + 0.102*(max (2*|sin (π*t)|-5.65*N) 0)^2 ≤ U

variable {U N t : ℝ}

lemma PhaseBound.tangent (h : PhaseBound U N t) {w : ℝ} (hw : 0 ≤ w) :
    (0.155-5.65*w)*N+w*(2*|sin (π*t)|)-w^2/(4*0.102) ≤ U := by
  let z := max (2*|sin (π*t)|-5.65*N) 0
  have he := mul_le_mul_of_nonneg_left (show 2*|sin (π*t)|-5.65*N ≤ z from
    le_max_left _ _) hw
  change 0.155*N + 0.102*z^2 ≤ U at h
  linear_combination h + he + (1/(4*0.102))*sq_nonneg (2*0.102*z-w)

lemma PhaseBound.small (h : PhaseBound U N t) (hu : U < 0.03302) :
    2*|sin (π*t)| < 1.271 := by
  linarith only [h.tangent (w := 0.155/5.65) (by norm_num),hu]

lemma near_phase (h : 2*|sin (π*t)| < 1.271) :
    ∃ j : ℤ, 5.75*|(j:ℝ)-t| ≤ 2*|sin (π*t)| := by
  let j : ℤ := ⌊t+1/2⌋
  let d := |(j:ℝ)-t|
  have hd : 0 ≤ d := abs_nonneg _
  have hu : d ≤ 1/2 := by
    unfold d
    rw [abs_le]
    have hl := Int.floor_le (t+1/2)
    have hh := Int.lt_floor_add_one (t+1/2)
    dsimp [j]
    constructor <;> linarith
  have hz : π*d ≤ π/2 := by linarith [mul_le_mul_of_nonneg_left hu pi_pos.le]
  have hw : |sin (π*d)| = |sin (π*t)| := by
    rw [show π*d = |(j:ℝ)*π-π*t| by rw [show (j:ℝ)*π-π*t=π*((j:ℝ)-t) by ring,abs_mul,abs_of_pos pi_pos]]
    have aux (z : ℝ) : |sin (|z|)| = |sin z| := by
      rcases le_total 0 z with hh|hh
      · rw [abs_of_nonneg hh]
      · rw [abs_of_nonpos hh,sin_neg,abs_neg]
    rw [aux,Real.sin_int_mul_pi_sub]
    simp [abs_mul,abs_zpow]
  have hh : d < 0.22 := by
    by_contra! hbad
    have hs := sin_le_sin_of_le_of_le_pi_div_two (x := 0.691) (by linarith [pi_pos])
      hz (by linarith [mul_le_mul pi_gt_d4.le hbad (by norm_num) pi_pos.le])
    have he := (Phase.sin_seventh (by norm_num : (0:ℝ) ≤ 0.691)).trans
      (hs.trans (le_abs_self _))
    rw [hw] at he
    norm_num [Phase.sin7] at he
    linarith
  refine ⟨j,?_⟩
  have hs := sin_le_sin_of_le_of_le_pi_div_two (x := 3.14*d)
    (by linarith [pi_pos]) hz (mul_le_mul_of_nonneg_right pi_gt_d2.le hd)
  have he := (Frequency.sin_lower (3.14*d) (by positivity)).trans (hs.trans (le_abs_self _))
  rw [hw] at he
  change 5.75*d ≤ _
  have ht : d^2 ≤ (0.22:ℝ)^2 := by nlinarith
  linarith only [hd,he,mul_le_mul_of_nonneg_left ht hd]

end Zolotarev.Seven
