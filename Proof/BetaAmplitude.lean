module

public import Proof.BetaLog

@[expose] public section

/-! Cubic error bounds for the central height. -/
noncomputable section
namespace Zolotarev.Beta
open Set Real MeasureTheory Function BerryEsseen
namespace Bias
variable (b : Bias) {n k : ℕ}

def A := (1/b.v-1)/12
def a := b.d/(2*b.v)
def L := b.A*b.main+b.loss

lemma A_eq (hk : k < n) (hp : (n:ℝ)*b.p = k) :
    1/(12*(n:ℝ)) - 1/(12*(k:ℝ)) - 1/(12*(↑(n-k):ℝ)) = -b.A/n := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have := b.pos
  have := b.qpos
  rw [← hp,← b.mean_complement hk hp,A,v]
  field_simp
  linarith only [b.sum]

lemma log_amp (hk : k < n) (hp : (n:ℝ)*b.p = k) :
    log (b.height n k) ∈ Icc (-b.A/n - 1/(360*(n:ℝ)^3))
      (-b.A/n + (1/b.p^3+1/b.q^3)/(360*(n:ℝ)^3)) := by
  have hn : 0 < n := by omega
  have hh : 0 < k := Nat.cast_pos (α := ℝ) |>.mp (hp ▸ mul_pos (Nat.cast_pos.mpr hn) b.pos)
  have hm : 0 < n-k := by omega
  rw [b.log_height hk hp,← b.A_eq hk hp]
  constructor
  · have hlo := stirling_lower hn
    unfold correction at hlo
    linarith only [hlo,stirlingLogRemainder_le hh,stirlingLogRemainder_le hm]
  · have hl := stirling_lower hh
    have hr := stirling_lower hm
    unfold correction at hl hr
    have ht : (1/b.p^3+1/b.q^3)/(360*(n:ℝ)^3) =
        1/(360*(k:ℝ)^3)+1/(360*(↑(n-k):ℝ)^3) := by
      rw [← hp,← b.mean_complement hk hp]
      have := b.pos
      have := b.qpos
      field_simp
    rw [ht]
    linarith only [hl,hr,stirlingLogRemainder_le hn]

lemma initial_lower (hk : k < n) (hp : (n:ℝ)*b.p = k) :
    b.main-b.L/n + (b.A*b.loss-b.main/(360*n)+b.loss/(360*(n:ℝ)^2))/(n:ℝ)^2 ≤
      √(2*π)*√((n:ℝ)*b.v)*((∑ j ∈ Finset.range (k+1), bernoulliSumMass b.p n j) - 1/2) := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have ht := (b.log_amp hk hp).1
  have he := add_one_le_exp (log (b.height n k))
  rw [exp_log (b.height_pos hk)] at he
  have hpos : 0 ≤ b.main-b.loss/n := by
    have hd := b.dnn
    have hv := b.vpos
    have hq : 1/2 ≤ b.q := by linarith only [b.sum,b.order]
    have h₁ : 1 ≤ (n:ℝ)*b.p := by
      rw [hp]
      have : 0 < k := Nat.cast_pos (α := ℝ) |>.mp (hp ▸ mul_pos hn b.pos)
      exact_mod_cast this
    have h₂ : 1/2 ≤ n*b.v := by
      rw [v,← mul_assoc]
      nlinarith
    have h₃ : 1 ≤ (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have h₄ : b.d ≤ 1 := by unfold d;linarith [b.sum,b.pos]
    rw [main,b.loss_eq]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h₃ hv.le,
      mul_le_mul_of_nonneg_right h₄ hv.le, pow_le_pow_left₀ hd h₄ 3,
      mul_nonneg (sub_nonneg.mpr h₃) (mul_nonneg hd hv.le)]
  calc
    _ = (-b.A/n-1/(360*(n:ℝ)^3)+1)*(b.main-b.loss/n) := by
      unfold L
      field_simp
      ring
    _ ≤ b.height n k*(b.main-b.loss/n) :=
      mul_le_mul_of_nonneg_right ((add_le_add_left ht 1).trans he) hpos
    _ ≤ _ := by
      rw [height,mul_assoc]
      have := b.vpos
      exact mul_le_mul_of_nonneg_left (b.central_cdf hk hp).1 (by positivity)

end Bias
end Zolotarev.Beta
