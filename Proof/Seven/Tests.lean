module

public import Proof.Seven.Weights

@[expose] public section

noncomputable section
namespace Zolotarev.Seven
open Finset

/-- Zero is the original quadratic. Positive indices add one of the
five affine terms. The two boundary rays use h = u - 1/3. -/
inductive Test (m : ℕ) (h : ℝ) : ℕ → Prop where
  | dead (hd : m = 0) : Test m h 0
  | low (hm : m ≠ 0) (hh : h + 1/3 ≤ 0) : Test m h 0
  | high (hm : m ≠ 0) (hh : 57/100 ≤ h + 1/3) : Test m h 0
  | cap (hm : m ≠ 0) : Test m h 1
  | prev (hm : m ≠ 0) : Test m h 2
  | next (hm : m ≠ 0) : Test m h 3
  | left (hm : m ≠ 0) (he : m ≠ 2) : Test m h 4
  | right (hm : m ≠ 0) (hh : 55/100 ≤ h + 1/3) : Test m h 4
  | budget (hm : m ≠ 0) : Test m h 5

def part (a : ℕ → ℝ) (j : ℕ) (h : ℝ) :=
  if j = 0 then 0 else a (2*j+2) + a (2*j+3)*h

def score (a : ℕ → ℝ) (r : ℝ) (j : ℕ) (h : ℝ) :=
  a 2 + a 3*h + (a 1+r)*h^2 + part a j h

lemma inside_real {k x y : ℤ} {m : ℕ} {a : ℕ → ℤ}
    (hk : 0 < k) (hin : inside k x y m a = true) (hm : m ≠ 0)
    {h : ℝ} {j : ℕ} (ht : Test m h j) :
    parab k x y h + part (fun i => (a i:ℝ)) j h < 0 := by
  simp only [inside,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hin
  obtain ⟨⟨⟨⟨⟨⟨⟨hl,hu⟩,hc⟩,hp⟩,hn⟩,he⟩,hr⟩,hb⟩ := hin
  cases ht with
  | dead hh => contradiction
  | low _ hh =>
    simpa [part] using ray_real hk hl (Or.inl rfl) (h := h) (by push_cast; linarith)
  | high _ hh =>
    simpa [part] using ray_real hk hu (Or.inr rfl) (h := h) (by push_cast; linarith)
  | cap _ =>
    have H := neg_real hk hc h
    norm_num [part,parab] at H ⊢
    linarith
  | prev _ =>
    have H := neg_real hk hp h
    norm_num [part,parab] at H ⊢
    linarith
  | next _ =>
    have H := neg_real hk hn h
    norm_num [part,parab] at H ⊢
    linarith
  | left _ he' =>
    have H := neg_real hk (he.resolve_left he') h
    norm_num [part,parab] at H ⊢
    linarith
  | right _ hh =>
    have H := ray_real hk hr (Or.inr rfl) (h := h) (by push_cast; linarith)
    norm_num [part,parab] at H ⊢
    linarith
  | budget _ =>
    have H := neg_real hk hb h
    norm_num [part,parab] at H ⊢
    linarith

lemma entry_real {c : Cell} {i : ℕ} (he : entry c i = true)
    {h : ℝ} {j : ℕ} (ht : Test c.mode h j) :
    score (fun a => (c.get a i:ℝ)) c.charge j h < 0 := by
  simp only [entry,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at he
  obtain ⟨⟨hk,_⟩,he⟩ := he
  have hh : parab (c.k i) (c.get 2 i) (c.get 3 i) h +
      part (fun a => (c.get a i:ℝ)) j h < 0 := by
    split at he
    · have h0 : j = 0 := by cases ht <;> first | rfl | contradiction
      subst j
      simpa [part] using neg_real hk he h
    · exact inside_real hk he ‹_› ht
  simp only [parab,Cell.k,Int.cast_sub,Int.cast_neg,Int.cast_natCast] at hh
  unfold score
  linarith only [hh]

theorem average_score (c : Cell) (t : ℝ) (j : ℕ) (h : ℝ) :
    score (ctrl c t) c.charge j h =
      ∑ i ∈ range 417, weight t i * score (fun a => (c.get a i:ℝ)) c.charge j h := by
  by_cases hj : j = 0
  all_goals
    simp only [score,ctrl,part,hj,ite_true,ite_false,add_zero,add_mul,mul_add,
      ← mul_assoc, sum_add_distrib,← sum_mul,partition,one_mul]

theorem control_test {c : Cell} {t : ℝ} (hc : valid c = true)
    (ht : t ∈ Set.Icc (0:ℝ) 1) {h : ℝ} {j : ℕ} (hd : Test c.mode h j) :
    score (ctrl c t) c.charge j h < 0 := by
  rw [average_score]
  apply below_zero ht
  have hh := (Bool.and_eq_true _ _).mp hc
  intro i hi
  exact entry_real ((every_iff _ _).mp hh.2 i hi) hd

end Zolotarev.Seven
