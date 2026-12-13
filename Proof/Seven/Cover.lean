module

public import Proof.Seven.Tests
public import Proof.Seven.Index
public import Proof.Seven.Link0
public import Proof.Seven.Link1
public import Proof.Seven.Link2
public import Proof.Seven.Link3
public import Proof.Seven.Link4
public import Proof.Seven.Link5
public import Proof.Seven.Link6
public import Proof.Seven.Link7
public import Proof.Seven.Link8
public import Proof.Seven.Link9
public import Proof.Seven.Link10
public import Proof.Seven.Link11
public import Proof.Seven.Link12
public import Proof.Seven.Link13

@[expose] public section

namespace Zolotarev.Seven

theorem all_linked : ∀ c ∈ boxes, allClose c = true := by
  simp only [boxes, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨linked0, linked1, linked2, linked3, linked4, linked5, linked6, linked7, linked8, linked9, linked10, linked11, linked12, linked13⟩

theorem endpoints : ∀ c ∈ boxes, c.left ≤ 16000 ∧ c.right ≤ 16000 := by
  simp only [boxes, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  decide +kernel

theorem covered_aux {a b : ℕ} {l : List Cell}
    (hn : l ≠ []) (hs : chain b a l = true)
    {p : ℝ} (hl : (a:ℝ) ≤ p) (hr : p ≤ b) :
    ∃ c ∈ l, (c.left:ℝ) ≤ p ∧ p ≤ c.right := by
  induction l generalizing a with
  | nil => contradiction
  | cons c cs ih =>
    rw [chain,Bool.and_eq_true,beq_iff_eq] at hs
    obtain ⟨rfl,hchain⟩ := hs
    by_cases h : p ≤ c.right
    · exact ⟨c, List.mem_cons_self,hl,h⟩
    have hc : cs ≠ [] := by
      intro he
      simp only [he,chain,beq_iff_eq] at hchain
      apply h
      rw [hchain]
      exact hr
    obtain ⟨d,hd,h₁,h₂⟩ := ih hc hchain (le_of_not_ge h)
    exact ⟨d,List.mem_cons_of_mem _ hd,h₁,h₂⟩

theorem covered {p : ℝ} (hp : p ∈ Set.Icc (14/100:ℝ) (86/100)) :
    ∃ c ∈ boxes, ∃ t ∈ Set.Icc (0:ℝ) 1, p = atPoint c t ∧
      (c.left:ℝ) ≤ 16000*p ∧ 16000*p ≤ c.right := by
  obtain ⟨c,hc,hl,hr⟩ := covered_aux (by simp [boxes]) on_grid
    (p := 16000*p) (by push_cast; linarith [hp.1]) (by push_cast; linarith [hp.2])
  have va := box_valid c hc
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at va
  have hh : (c.left:ℝ) < c.right := by exact_mod_cast va.1.1.1
  have he := sub_pos.mpr hh
  refine ⟨c,hc,(16000*p-c.left)/(c.right-c.left),
    ⟨div_nonneg (by linarith) he.le,(div_le_one he).mpr (by linarith)⟩,?_,hl,hr⟩
  unfold atPoint
  field_simp
  ring

end Zolotarev.Seven
