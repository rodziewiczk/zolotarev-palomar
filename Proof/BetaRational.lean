module

public import Proof.BetaCenter

@[expose] public section

/-! A rational lower bound adapted to the two entropy branches.
Its derivative error factors through 1 - (p+y)(q-y). -/
noncomputable section
namespace Zolotarev.Beta
open Set Real

namespace Bias
variable (b : Bias) {x y : ℝ}

def Q (x : ℝ) := 3*b.v+2*b.d*x-x^2

lemma Q_pos (hx : x ∈ Ico 0 b.q) : 0 < b.Q x := by
  unfold Q
  have ht := b.T_pos (b.right_mem hx.1 hx.2)
  rw [b.T_eq] at ht
  linarith only [ht,b.vpos,mul_nonneg b.dnn hx.1]

def delta (x : ℝ) := b.D x - (3*x^2/2)/b.Q x

lemma deriv_delta (hx : x ∈ Ico 0 b.q) :
    HasDerivAt b.delta (x^3*(1-b.T x)/(b.T x * b.Q x^2)) x := by
  have hq : HasDerivAt b.Q (2*b.d-2*x) x := by
    unfold Q
    convert (((hasDerivAt_id' x).const_mul (2*b.d)).const_add (3*b.v)).sub
      ((hasDerivAt_id' x).pow 2) using 1
    norm_num
  have ht := b.T_pos (b.right_mem hx.1 hx.2)
  have he := b.Q_pos hx
  have hd := b.deriv_D (b.right_mem hx.1 hx.2)
  unfold delta
  convert hd.sub (((((hasDerivAt_id' x).pow 2).const_mul 3).div_const 2).div hq he.ne') using 1
  norm_num
  field_simp
  rw [T_eq,Q]
  linear_combination -x^3*b.decomp

theorem rational (hx : x ∈ Ico 0 b.q) : 3*x^2/2 ≤ b.Q x * b.D x := by
  have hd (t : ℝ) (ht : t ∈ Ico 0 b.q) := b.deriv_delta ht
  have hh : MonotoneOn b.delta (Ico 0 b.q) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    have hu := interior_subset ht
    rw [(hd t hu).deriv]
    have hv := b.T_pos (b.right_mem hu.1 hu.2)
    have hw : 0 ≤ 1-b.T t := by linarith [b.T_cap t]
    exact div_nonneg (mul_nonneg (pow_nonneg hu.1 _) hw) (by positivity)
  have he := hh ⟨le_rfl,b.qpos⟩ hx hx.1
  simp only [delta,at_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_div,sub_zero] at he
  rw [mul_comm (b.Q x)]
  exact (div_le_iff₀ (b.Q_pos hx)).mp (sub_nonneg.mp he)

end Bias
end Zolotarev.Beta
