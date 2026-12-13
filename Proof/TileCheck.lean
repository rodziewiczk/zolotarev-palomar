module

public import Proof.TileSum

@[expose] public section

/-! A successful integer comparison covers every real parameter between
the input endpoints. The index k = 0 denotes an infinite upper endpoint. -/
namespace Zolotarev.Projection
open Real Set Seven.FP Central Bridge BerryEsseen
variable {n m k a b i j : ℕ} {u p v w x y L : ℝ} {mode : Bool} {I J W V : Box} {R S : Roof}
variable {c : ℕ}

def tileRoof (mode : Bool) (m k i j a b c : ℕ) :=
  let I := Box.pos i j
  let V := I.variance
  let W := spreadBox m k V
  scoreU mode m I V (totalRoof mode I.skew W a b c)

def test (mode : Bool) (m k i j a b c : ℕ) : Bool :=
  let R := tileRoof mode m k i j a b c
  decide (19 ≤ m ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ (mode = true → j ≤ 5000000000) ∧ R.p ≤ R.q)

def Region (m k i j : ℕ) : Prop :=
  ∀ {n : ℕ}, m ≤ n → (k = 0 ∨ n ≤ k) → ∀ {p : ℝ}, p ∈ Icc (val i) (val j) →
    0.13 ≤ p*(1-p) → Paid n p (p*(1-p))

lemma Below.nonpos (h : Below x R) (hr : R.p ≤ R.q) : x ≤ 0 := by
  apply le_trans h
  exact sub_nonpos.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hr) mp.le)

theorem region (hc : test mode m k i j a b c = true) : Region m k i j := by
  simp only [test,decide_eq_true_eq] at hc
  obtain ⟨hm,ha,hb,hc,hs,hr⟩ := hc
  intro n hn hk p hp hv
  let I := Box.pos i j
  have he : Enc p I := encPos hp.1 ⟨(nn i).trans hp.1,hp.2⟩
  have hf : p*(1-p) ∈ Icc (0.13:ℝ) (1/4) := ⟨hv,by nlinarith only [sq_nonneg (p-1/2)]⟩
  have ht := he.variance rfl hf
  have hh : mode = true → 0 ≤ 1-2*p := by
    intro h
    have hg : val j ≤ val 5000000000 :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (hs h)) mp.le
    have hl := hp.2.trans hg
    norm_num [val,M] at hl
    linarith
  have hw : Window n p (p*(1-p)) (width n (p*(1-p))) mode I.skew (spreadBox m k I.variance) :=
    ⟨hm.trans hn,hf,rfl,rfl,he.skew,spread_enc hm hn hk ht (var_floor I),hh⟩
  obtain ⟨L,hL,hU⟩ := hw.sums ha hb hc
  have hx : 0 ≤ p*(1-p) := by linarith
  exact hw.paid hm hn ⟨var_floor I,ht.low hx⟩ hL ((score_bound mode m he ht hx hU).nonpos hr)

end Zolotarev.Projection
