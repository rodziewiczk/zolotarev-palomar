module

public import Proof.Zolotarev.Packing

@[expose] public section

/-!
The overshoot staircase. Its supremum description equals the sum of
positive increments because the increments decrease in the index.
-/

noncomputable section
namespace Zolotarev.Cut

open MeasureTheory Set

def slope (x : ℝ) (j : ℕ) (u : ℝ) : ℝ := max (u-(2*j+1)*x) 0

def piece (x : ℝ) (j : ℕ) (u : ℝ) : ℝ := j*u-j^2*x

def staircase (x u : ℝ) := ⨆ j : ℕ, piece x j u

variable {x u : ℝ}

lemma measurable_slope (x : ℝ) (j : ℕ) : Measurable (slope x j) :=
  (measurable_id.sub measurable_const).max measurable_const

lemma measurable_staircase (x : ℝ) : Measurable (staircase x) :=
  Measurable.iSup fun _ => (measurable_const.mul measurable_id).sub measurable_const

lemma piece_sq (hx : 0 < x) (j : ℕ) (u : ℝ) : piece x j u ≤ u^2/(4*x) := by
  rw [le_div_iff₀ (by positivity)]
  unfold piece
  nlinarith [sq_nonneg (u-2*j*x)]

lemma piece_le (hx : 0 < x) (j : ℕ) (u : ℝ) : piece x j u ≤ staircase x u :=
  le_ciSup (show BddAbove (range fun i => piece x i u) from
    ⟨u^2/(4*x),by rintro _ ⟨i,rfl⟩; exact piece_sq hx i u⟩) j

lemma staircase_nonneg (hx : 0 < x) (u : ℝ) : 0 ≤ staircase x u := by
  simpa [piece] using piece_le hx 0 u

theorem staircase_sq (hx : 0 < x) (u : ℝ) : staircase x u ≤ u^2/(4*x) :=
  ciSup_le (fun j => piece_sq hx j u)

lemma integrable_staircase {ν : Measure ℝ} (hx : 0 < x)
    (hi : Integrable (fun u => u^2) ν) : Integrable (staircase x) ν :=
  (hi.div_const (4*x)).mono' (measurable_staircase x).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun u => by
      rw [Real.norm_eq_abs,abs_of_nonneg (staircase_nonneg hx _)]
      exact staircase_sq hx u))

lemma piece_succ (x u : ℝ) (j : ℕ) :
    piece x (j+1) u = piece x j u + (u-(2*j+1)*x) := by
  unfold piece
  push_cast
  ring

lemma staircase_partial (hx : 0 < x) (u : ℝ) (m : ℕ) :
    ∃ j : ℕ, j ≤ m ∧ ∑ i ∈ Finset.range m, slope x i u = piece x j u := by
  induction m with
  | zero => exact ⟨0,le_rfl,by simp [piece]⟩
  | succ m ih =>
    obtain ⟨j,hj,he⟩ := ih
    rw [Finset.sum_range_succ,he]
    rcases le_or_gt u ((2*m+1)*x) with hl|hl
    · exact ⟨j,by omega,by rw [slope,max_eq_right (sub_nonpos.mpr hl),add_zero]⟩
    · have hp (i : ℕ) (hi : i ∈ Finset.range m) :
          slope x i u = piece x (i+1) u - piece x i u := by
        have hle : (i:ℝ) ≤ m := Nat.cast_le.mpr (Finset.mem_range.mp hi).le
        rw [piece_succ,slope,max_eq_left (by nlinarith)]
        ring
      rw [Finset.sum_congr rfl hp,Finset.sum_range_sub (fun i => piece x i u)] at he
      refine ⟨m+1,le_rfl,?_⟩
      rw [piece_succ,slope,max_eq_left (sub_nonneg.mpr hl.le),← he]
      simp [piece]

theorem partial_le_staircase (hx : 0 < x) (u : ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range m, slope x i u ≤ staircase x u := by
  obtain ⟨j,_,he⟩ := staircase_partial hx u m
  rw [he]
  exact piece_le hx j u

lemma staircase_small (hx : 0 < x) (hu : u ≤ 2*x) :
    staircase x u = max (u-x) 0 := by
  apply le_antisymm
  · apply ciSup_le
    intro j
    rcases j with _|j
    · simp [piece]
    · apply le_max_of_le_left
      unfold piece
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (sub_nonneg.mpr hu),
        mul_nonneg (sq_nonneg (j:ℝ)) hx.le]
  · exact max_le (by simpa [piece] using piece_le hx 1 u) (staircase_nonneg hx u)

end Zolotarev.Cut
