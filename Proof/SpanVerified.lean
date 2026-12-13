module

public import Proof.SpanGrid

@[expose] public section

noncomputable section
namespace Zolotarev.Span.Grid
open MeasureTheory Set Real Frequency Seven.Smoothing Seven.FP Seven.Grid

variable {l r w N : ℕ} {a : ℝ}

lemma scale_sum (hn : 0 < N) (hr : Up a r)
    (ht : 400*r*(sumHiAt l r w N N + N*up w (Large.Grid.tailHi l)) ≤ 163*N*M*M) :
    a*(val (sumHiAt l r w N N)/N + val (up w (Large.Grid.tailHi l))) ≤ 0.4075 := by
  have hm := mp
  have hn' : 0 < (N:ℝ) := by positivity
  apply (mul_le_mul_of_nonneg_right hr.2 (add_nonneg
    (div_nonneg (nn _) hn'.le) (nn _))).trans
  have he : 400*(r:ℝ)*((sumHiAt l r w N N:ℝ)+N*(up w (Large.Grid.tailHi l):ℝ)) ≤ 163*N*M*(M:ℝ) :=
    by exact_mod_cast ht
  unfold val
  field_simp
  linarith

theorem sound (hc : check l r w N = true) (hl : Dn a l) (hr : Up a r) :
    Sufficient a (val w) := by
  rw [check,decide_eq_true_iff] at hc
  obtain ⟨hp,hn,hg,_,ht⟩ := hc
  intro L H hL hH h₁ h₂
  obtain ⟨hf,he⟩ := join hL hH
  have hu (i : ℕ) (hi : i < N) (s : ℝ) (hs : s ∈ Ioo ((i:ℝ)/N) (((i+1:ℕ):ℝ)/N)) :
      piece L H s ≤ val (panelRule (firstHi l r w) (secondHi l w) N i) :=
    slot_rule hn hg hi
      (fun hx hy h => (h₁ _ h).trans (first_up hl hr hx hy h))
      (fun hx hy h line hh => (h₂ _ h).trans (second_up hl hx hy h line hh)) hs
  have hi := sum_rule (g := sumHiAt l r w N) rfl (fun _ => rfl) hn hf hu (le_refl N)
  rw [div_self (by positivity : (N:ℝ) ≠ 0),he] at hi
  have hw : Up (val w) w := ⟨nn _,le_rfl⟩
  have ht' := hw.mul ⟨show 0 ≤ Large.tail a by unfold Large.tail; positivity, Large.Grid.tail_up hl hp⟩
  exact le_trans (mul_le_mul_of_nonneg_left (add_le_add hi ht'.2) hr.1)
    (scale_sum hn hr ht)

lemma factor {g : ℝ} (hc : 14*M ≤ 10*w ∨ 435*M*M+80*r*w ≤ 435*M*w)
    (hr : Up a r) (hg : g ≤ 1.4) (hp : 0 < g) (ht : 4.35*(g-1) ≤ 0.8*a*g) :
    g ≤ val w := by
  have hm := mp
  rcases hc with h|h
  · apply hg.trans
    have hh : 14*(M:ℝ) ≤ 10*w := by exact_mod_cast h
    rw [val,le_div_iff₀ hm]
    linarith
  have he : 435*(M:ℝ)*M + 80*r*(w:ℝ) ≤ 435*M*(w:ℝ) := by exact_mod_cast h
  have he' : 4.35 + 0.8*val r*val w ≤ 4.35*val w := by
    unfold val
    field_simp
    linarith
  have ht' : 4.35*(g-1) ≤ 0.8*val r*g := ht.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr.2 (by norm_num)) hp.le)
  linarith only [mul_le_mul_of_nonneg_right he' hp.le,mul_le_mul_of_nonneg_right ht' (nn w)]

theorem cover {g : ℝ} (hg : g ≤ 1.4) (hp : 0 < g) (ht : 4.35*(g-1) ≤ 0.8*a*g)
    (hc : check l r w N = true) (hl : Dn a l)
    (next : Dn a r → ∃ G, g ≤ G ∧ Sufficient a G) : ∃ G, g ≤ G ∧ Sufficient a G := by
  rcases le_total a (val r) with h|h
  · have hr : Up a r := ⟨(nn _).trans hl,h⟩
    refine ⟨_,?_,sound hc hl hr⟩
    rw [check,decide_eq_true_iff] at hc
    exact factor hc.2.2.2.1 hr hg hp ht
  · exact next h

end Zolotarev.Span.Grid
