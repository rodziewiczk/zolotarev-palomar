module

public import Proof.ArcFine
public import Proof.ArcVerify

@[expose] public section

/-! Supplementary tests on the first localized windows. -/

noncomputable section
namespace Zolotarev.Arc
open Real MeasureTheory Set Seven.Direct Seven.Direct.Grid Seven.Tariff Seven.Comparison
variable {p i j k l r e : ℕ} {u t U : ℝ} {b : Bool}


def Refined3 (u t : ℝ) :=
  0 ≤ surface three false u t →
    u ∈ Icc (0.414:ℝ) 0.444 ∧ 3*u-t ≤ 0.375 ∧
    surface three false u t < 0.000346 ∧
    (0.437 < u → surface three false u t < 0.00025)

def Refined4 (u t : ℝ) :=
  out false fine u t ∨
    (u ∈ Icc (0.3565:ℝ) 0.362 ∧ 4*u-t ≤ 0.443 ∧ out false finer u t)

lemma refine3_ok (hd : Domain l r i j) (h : refine3 l r i j = true)
    (hp : u ∈ Icc (point l) (point r)) (ht : t ∈ Icc (time i) (time j)) :
    Refined3 u t := by
  intro h₀
  have hc := check3 hd hp ht h
  unfold limit3 at hc
  split at hc
  next hw =>
    have hh := window_ok hw hp ht
    norm_num at hh
    refine ⟨by norm_num; exact hh.1,by linarith [hh.2],?_⟩
    split at hc
    next hr =>
      have ha : (1000:ℝ)*r ≤ 437*unit := by exact_mod_cast hr
      have hb := hp.2
      rw [point,le_div_iff₀ unit_pos] at hb
      norm_num at hc
      exact ⟨by linarith,fun hx => absurd
        (mul_lt_mul_of_pos_right hx unit_pos) (by linarith)⟩
    next =>
      norm_num at hc
      exact ⟨by linarith,fun _ => by linarith⟩
  next =>
    norm_num at hc
    exact absurd hc (not_lt.mpr h₀)

lemma refine4_ok (hd : Domain l r i j) (h : refine4 l r i j = true)
    (hp : u ∈ Icc (point l) (point r)) (ht : t ∈ Icc (time i) (time j)) :
    Refined4 u t := by
  simp only [refine4,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_iff] at h
  rcases h with h|⟨⟨hw,hl⟩,h⟩
  · exact Or.inl (check4 hd hp ht h)
  have he := window_ok hw hp ht
  have ha : (713:ℝ)*unit ≤ 2000*l := by exact_mod_cast hl
  have hb := hp.1
  rw [point,div_le_iff₀ unit_pos] at hb
  norm_num at he
  refine Or.inr ⟨⟨?_,by linarith [he.1.2]⟩,by linarith [he.2],check4 hd hp ht h⟩
  apply le_of_mul_le_mul_right _ unit_pos
  linarith only [ha,hb]

end Zolotarev.Arc
