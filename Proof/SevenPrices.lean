module

public import Proof.ShortColumns
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
The five affine comparisons in the common power input. The original
rounding is upward for the constant coefficients. All slope coefficients
of these corrections are exact, even when the displacement is negative.
-/

noncomputable section
namespace Zolotarev.Seven

def factor (p : ℝ) := 14*p*(1-p)*denom

def affine (t j w N : ℝ) :=
  (0.155-5.65*0.0175)*N + w*5.75*(j-t) - 0.0175^2/(4*0.102)

def price (p u : ℝ) : ℕ → ℝ
  | 1 => 0.03302
  | 2 => affine (7*p-u) 2 (-0.0175) 0
  | 3 => affine (7*p-u) 4 0.0175 0
  | 4 => affine (7*p-u) 3 0.0175 0
  | 5 => affine (7*p-u) 3 0.0175 0.11
  | _ => 0

theorem correction {p : ℝ} (hp : 0 ≤ p) (u : ℝ) {j : ℕ} (hj : j ≤ 5) :
    -(factor p * price p u j) ≤ part (raw p) j (u-1/3) := by
  have hh : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [part,price,factor,denom,affine,raw4,raw5,raw6,raw7,raw8,raw9,raw10,
      raw11,raw12,raw13] <;> linarith only [hp,sq_nonneg p]

def Envelope (p u γ U : ℝ) :=
  allowance (u-1/3) + factor p*U ≤ score (raw p) (rate*γ*denom) 0 (u-1/3)

variable {p u γ U : ℝ}

theorem Envelope.test (h : Envelope p u γ U) (hp : p ∈ Set.Icc (14/100:ℝ) (86/100))
    {j : ℕ} (hj : j ≤ 5) (hv : price p u j ≤ U) : viable p u γ j := by
  have hp₀ : 0 ≤ p := by linarith [hp.1]
  have hk : 0 ≤ factor p := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp₀)
    (by linarith [hp.2])) (by norm_num [denom])
  have he := correction hp₀ u hj
  rw [Envelope,score,show part (raw p) 0 (u-1/3) = 0 by simp [part]] at h
  rw [viable,score]
  linarith only [h,he,mul_le_mul_of_nonneg_left hv hk]

end Zolotarev.Seven
