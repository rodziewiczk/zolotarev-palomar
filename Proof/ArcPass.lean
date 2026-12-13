module

public import Proof.ArcMix

@[expose] public section

/-! Interpretation of the corner tests. -/

noncomputable section
namespace Zolotarev.Arc
open Real MeasureTheory Set Seven.Direct Seven.Direct.Grid Seven.Tariff Seven.Comparison
variable {p i j k l r e : ℕ} {u t U : ℝ} {b : Bool}


structure Domain (l r i j : ℕ) : Prop where
  left : point l ∈ band
  right : point r ∈ band
  bottom : time i ∈ Icc (0:ℝ) 2
  top : time j ∈ Icc (0:ℝ) 2

lemma adjust (m : Model) (full : Bool) (hn : m.n ≤ 4)
    (hp : point p ∈ band) (hi : time i ∈ Icc (0:ℝ) 2) (e : ℕ) :
    (baseN m:ℝ)*(surface m full (point p) (time i)+(e:ℝ)/baseN m)+bottomN m p i ≤
      ↑(highN m full p i+e:ℕ) := by
  rw [mul_add,mul_div_cancel₀ _ (base_pos m).ne',Nat.cast_add]
  linarith only [node_upper m full hn hp hi]

lemma pass_ok {q : Test} (hp : point p ∈ band) (hi : time i ∈ Icc (0:ℝ) 2)
    (h : pass q b e p i = true) :
    pairAt (main b) (other b) (criterion q) (point p) (time i) ((e:ℝ)/baseN model4) := by
  rw [pass,decide_eq_true_iff] at h
  have ha := adjust (main b) false (by cases b <;> decide) hp hi e
  have hb := adjust (other b) true (by cases b <;> decide) hp hi e
  rw [show baseN (main b)=baseN model4 by cases b <;> rfl] at ha
  rw [show baseN (other b)=baseN model4 by cases b <;> rfl] at hb
  exact signed q (base_pos model4) ha hb h

lemma below_ok {c : ℕ} (hp : point p ∈ band) (hi : time i ∈ Icc (0:ℝ) 2)
    (h : below c e p i = true) :
    pairAt three three (fun x _ => x < (c:ℝ)/1000000) (point p) (time i)
      ((e:ℝ)/baseN three) := by
  rw [below,decide_eq_true_iff] at h
  have hh : 1000000*(↑(highN three false p i+e:ℕ):ℝ) <
      1000000*bottomN three p i+(c:ℝ)*baseN three := by exact_mod_cast h
  change surface three false _ _+_ < _
  apply lt_of_mul_lt_mul_left _ (base_pos three).le
  linarith only [adjust three false (by decide) hp hi e,hh]

lemma corners_ok {m w : Model} {P : ℝ → ℝ → Prop} {f : ℕ → ℕ → Bool}
    (hm : m.n ≤ 4) (hw : w.n ≤ 4) (hc : ClosedUnderMix P)
    (hD : Domain l r i j) (hp : u ∈ Icc (point l) (point r))
    (ht : t ∈ Icc (time i) (time j)) (he : corners f l r i j = true)
    (h : ∀ {p k : ℕ}, point p ∈ band → time k ∈ Icc (0:ℝ) 2 → f p k = true →
      pairAt m w P (point p) (time k) (cost l r i j)) :
    P (surface m false u t) (surface w true u t) := by
  simp only [corners,Bool.and_eq_true] at he
  refine interpolate hc hm hw hD.left hD.right hp ht ?_
  rintro _ (rfl|rfl) _ (rfl|rfl)
  · exact h hD.left hD.bottom he.1.1.1
  · exact h hD.left hD.top he.1.1.2
  · exact h hD.right hD.bottom he.1.2
  · exact h hD.right hD.top he.2

lemma check4 {q : Test} (hD : Domain l r i j) (hp : u ∈ Icc (point l) (point r))
    (ht : t ∈ Icc (time i) (time j))
    (he : corners (pass q b (errorN model4 l r i j)) l r i j = true) :
    criterion q (surface (main b) false u t) (surface (other b) true u t) := by
  refine corners_ok (by cases b <;> decide) (by cases b <;> decide) (joint_mix q) hD hp ht he ?_
  intro p k ha hb hh
  rw [← cost_value model4 hp ht]
  exact pass_ok ha hb hh

lemma check3 {c : ℕ} (hD : Domain l r i j) (hp : u ∈ Icc (point l) (point r))
    (ht : t ∈ Icc (time i) (time j))
    (he : corners (below c (errorN three l r i j)) l r i j = true) :
    surface three false u t < c/1000000 := by
  refine corners_ok (m := three) (w := three) (by decide) (by decide)
    (linear_mix _) hD hp ht he ?_
  intro p k ha hb hh
  rw [← cost_value three hp ht]
  exact below_ok ha hb hh

end Zolotarev.Arc
