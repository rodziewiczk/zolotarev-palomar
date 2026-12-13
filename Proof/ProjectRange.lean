module

public import Proof.ProjectReduction

@[expose] public section

/-! A sufficient bound with no threshold in its hypotheses.
The quadratic penalty is capped outside the central range. -/
noncomputable section
namespace Zolotarev.Projection
open MeasureTheory ProbabilityTheory Filter Set Real BerryEsseen Bridge Central
open scoped Topology
open Seven.Comparison
open Seven.Direct (phaseAt gen angle phase_norm)
open Zolotarev.Uniform (integrand reflected lowerHalf surplus)
variable {n : ℕ} {p v z w u s : ℝ}
open Zolotarev.Uniform (target)

def budget (p : ℝ) := 0.016-10*(p-0.419)^2

def penalty (n : ℕ) (p : ℝ) := min 0.14 (max 0 (0.0743-0.149*n*budget p))

def Bound (n : ℕ) : Prop :=
  ∀ p : ℝ, p ∈ Ioo (0:ℝ) 1 → 0.13 ≤ p*(1-p) →
    ∃ M : ℝ, Major n p (p*(1-p)) M ∧ cost n (p*(1-p)) M ≤ -penalty n p

lemma range (hn : 19 ≤ n) (he : v = p*(1-p)) (hv : 0.13 ≤ v)
    (hh : penalty n p < bonus z/(2*v)) :
    p ∈ Icc (0.376:ℝ) 0.46 ∧ z ∈ Icc (-(2/3):ℝ) 0 ∧ 0.234 ≤ v ∧
    0.0743-0.149*n*budget p ≤ penalty n p := by
  have hn' : 19 ≤ (n:ℝ) := by exact_mod_cast hn
  have hv' : 0 < 2*v := by linarith
  rw [lt_div_iff₀ hv'] at hh
  have hl : 0 ≤ penalty n p := le_min (by norm_num) (le_max_left _ _)
  have hu : penalty n p < 0.134 := lt_of_mul_lt_mul_right
    ((hh.trans_le (bonus_le z)).trans_le (by linarith only [hv])) hv'.le
  have hc : 0.0743-0.149*n*budget p ≤ penalty n p := by
    unfold penalty at *
    rcases le_total (max 0 (0.0743-0.149*n*budget p)) 0.14 with ht|ht
    · rw [min_eq_right ht]
      exact le_max_right _ _
    · rw [min_eq_left ht] at hu
      linarith only [hu]
  have ha : p ∈ Icc (0.357:ℝ) 0.481 := by
    have hh : -0.022 ≤ budget p := by
      by_contra! h
      linarith only [hu,hc,mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg (α := ℝ) n),hn']
    unfold budget at hh
    constructor <;> nlinarith only [hh]
  have hb : 0.229 ≤ v := by nlinarith only [he,ha.1,ha.2]
  have hk : penalty n p < 0.076 := lt_of_mul_lt_mul_right
    ((hh.trans_le (bonus_le z)).trans_le (by linarith only [hb])) hv'.le
  have hp : p ∈ Icc (0.376:ℝ) 0.46 := by
    have hh : -0.0007 ≤ budget p := by
      by_contra! h
      linarith only [hk,hc,mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg (α := ℝ) n),hn']
    unfold budget at hh
    constructor <;> nlinarith only [hh]
  have hd : 0.234 ≤ v := by nlinarith only [he,hp.1,hp.2]
  have hz : 0 < bonus z := lt_of_le_of_lt (mul_nonneg hl hv'.le) hh
  exact ⟨hp,⟨by by_contra! h; exact hz.ne' (bonus_vanish (.inl h.le)),
    by by_contra! h; exact hz.ne' (bonus_vanish (.inr h.le))⟩,hd,hc⟩

theorem locate (hn : 19 ≤ n) (h : Bound n) (hp : p ∈ Ioo (0:ℝ) 1)
    (hv : 0.13 ≤ p*(1-p)) (hs : 0 < surplus n (target n) p z) :
    p ∈ Icc (0.376:ℝ) 0.46 ∧ z ∈ Icc (-(2/3):ℝ) 0 ∧
    1.205*surplus n (target n) p z ≤ 0.149*n*budget p := by
  obtain ⟨M,hm,hc⟩ := h p hp hv
  have hi := major_surplus hn rfl hv hm z
  have hh := mul_pos (mul_pos normalScale_pos
    (sqrt_pos.mpr (show 0 < p*(1-p) by linarith))) hs
  obtain ⟨hr,hz,hm',ht⟩ := range hn rfl hv (z := z) (by linarith only [hh,hi,hc])
  have he : 1.205 ≤ normalScale*√(p*(1-p)) := by
    have hl : 0.482 ≤ √(p*(1-p)) := le_sqrt_of_sq_le (by linarith)
    nlinarith only [normalScale_window.1,hl]
  have ha : bonus z/(2*(p*(1-p))) ≤ 0.0743 := by
    rw [div_le_iff₀ (by linarith)]
    linarith only [bonus_le z,hm']
  exact ⟨hr,hz,by linarith only [mul_le_mul_of_nonneg_right he hs.le,hi,hc,ha,ht]⟩

end Zolotarev.Projection
