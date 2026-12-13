module

public import Proof.Seven.Capacity

@[expose] public section

namespace Zolotarev.Seven
noncomputable section

theorem mask_split {x y : ℕ} (h : (x ||| y) &&& mask = 0) :
    x &&& mask = 0 ∧ y &&& mask = 0 := by
  constructor <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    have h' := congrArg (fun z : ℕ => z.testBit i) h <;>
    simp only [Nat.testBit_and,Nat.testBit_or,Nat.zero_testBit] at * <;>
    cases hx : x.testBit i <;> cases hy : y.testBit i <;> cases hm : mask.testBit i <;>
    simp_all

theorem close_sound {c : Cell} {j : ℕ} (hc : close c j = true)
    (hl : c.left ≤ 16000) (hr : c.right ≤ 16000)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |source c j x y - target c j x y| ≤ slack x y := by
  simp only [close,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
  obtain ⟨⟨hp,hm⟩,ht⟩ := hc
  obtain ⟨ha,hb⟩ := mask_split ht
  have hd := (bound_source j hl hr).add (bound_target c j).neg
  have hp' := (bound_slack.add hd).accept capacity hp ha (by
    simp only [Int.cast_add,Int.cast_neg,Int.cast_natCast,eval_slack,
      eval_source,eval_target,sub_eq_add_neg]) hx hy
  have hm' := (bound_slack.add hd.neg).accept capacity hm hb (by
    simp only [Int.cast_add,Int.cast_neg,Int.cast_natCast,eval_slack,
      eval_source,eval_target,sub_eq_add_neg]) hx hy
  rw [abs_le]
  exact ⟨by linarith only [hp'],by linarith only [hm']⟩

end
end Zolotarev.Seven
