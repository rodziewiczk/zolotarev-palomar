module

public import Proof.Zolotarev.FixedRow

@[expose] public section

/-! A row can use any positive depth depthZ. The hypotheses involving square
roots are replaced by scalar inequalities so the rows can use rationals. -/

noncomputable section
namespace Zolotarev.Cut.LocalRow
open Set Real MeasureTheory

structure Sized (d : LocalRow) (n : ℕ) (m depthZ c v : ℝ) : Prop extends d.Safe n m where
  depth : 0 < depthZ
  lowerCut : d.α^2 ≤ d.s.l*(1-d.s.l)*depthZ^2
  positiveCut : 0 < d.b
  upperCut : v/(1-d.τ)*depthZ^2 ≤ d.b^2
  displacement : c*(v/(1-d.τ)) ≤ d.R^2
  pool : n*d.τ*(v/(1-d.τ)) ≤ d.S
  rightPool : d.plus = true → d.S ≤ d.s.l*d.V

abbrev Scaled (d : LocalRow) (n : ℕ) (m depthZ c : ℝ) :=
  d.Sized n m depthZ c (1/4)

abbrev Compact (d : LocalRow) (n : ℕ) (m depthZ c : ℝ) :=
  d.Sized n m depthZ c (d.u*(1-d.u))

variable {μ ν : Measure ℝ} {p w H m depthZ c : ℝ} {n : ℕ} {d : LocalRow}

def ordered (flag : Bool) (x y : ℝ) : Prop :=
  if flag then x ≤ y else y ≤ x

def need (flag : Bool) (μ ν : Measure ℝ) (p : ℝ) : ℝ :=
  if flag then variance μ ν p else second μ

theorem Sized.realize {v : ℝ} (h : d.Sized n m depthZ c v) (hx : p*(1-p) ≤ v) (hp : p ∈ Icc d.s.l d.u)
    (hw : w = p*(1-p)+variance μ ν p) (hv : 0 < variance μ ν p)
    (hh : H ≤ 0) (hh' : H^2 ≤ c) (ho : ordered d.plus (second μ) (second ν))
    (hf : need d.plus μ ν p ≤ d.τ*w) :
    d.Fits n μ ν p (√w*depthZ) (H*√w) := by
  have hn : (0:ℝ) ≤ n := by positivity
  have hp₀ : 0 < d.s.l := by linarith [h.lo]
  have hp' : 0 < p := hp₀.trans_le hp.1
  have hq : 0 < 1-p := by linarith [hp.2,h.hi]
  have ha : variance μ ν p ≤ need d.plus μ ν p ∧ second μ ≤ need d.plus μ ν p := by
    cases e : d.plus <;> simp [ordered,need,e] at ho ⊢ <;> unfold variance <;> nlinarith
  have hs := ha.1.trans hf
  have ht := sub_pos.mpr h.t.2
  have hl : d.s.l*(1-d.s.l) ≤ p*(1-p) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp.1) (show 0 ≤ 1-p-d.s.l by linarith [hp.2,h.span])]
  have hw' : 0 ≤ w := by nlinarith
  have hu : w ≤ v/(1-d.τ) := (le_div_iff₀ ht).mpr (by nlinarith)
  have he := sq_sqrt hw'
  have hy : (√w*depthZ)^2 = w*depthZ^2 := by rw [mul_pow,he]
  have hR : 0 < d.R := by linarith [h.radius.1]
  have hc : (H*√w)^2 ≤ d.R^2 := by
    rw [mul_pow,he]
    exact (mul_le_mul hh' hu hw' (by nlinarith [sq_nonneg H])).trans h.displacement
  have ht' : n*need d.plus μ ν p ≤ d.S := by
    refine le_trans ?_ h.pool
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf.trans (mul_le_mul_of_nonneg_left hu h.t.1.le)) hn
  have h₀ := (mul_le_mul_of_nonneg_left ha.2 hn).trans ht'
  have h₁ := (mul_le_mul_of_nonneg_left ha.1 hn).trans ht'
  refine ⟨hp,⟨?_,?_⟩,⟨?_,(mul_nonpos_of_nonpos_of_nonneg hh (sqrt_nonneg w)).trans
    (le_max_left _ _)⟩,?_,h₁,h₀,?_,?_,?_⟩
  · have := h.depth
    apply le_of_sq_le_sq _ (by positivity)
    rw [hy]
    exact h.lowerCut.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  · apply le_of_sq_le_sq _ h.positiveCut.le
    rw [hy]
    exact (mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans h.upperCut
  · nlinarith
  · rw [← mul_div_assoc,le_div_iff₀ ht]
    linarith only [hs,congrArg (fun u => d.τ*u) hw]
  · cases e : d.plus
    · simp [ordered,e] at ho
      exact (mul_le_mul_of_nonneg_left ho hn).trans (h₀.trans h.larger)
    · apply le_of_mul_le_mul_left _ hp₀
      have hμ : 0 ≤ second μ := integral_nonneg fun _ => sq_nonneg _
      have hν : 0 ≤ second ν := integral_nonneg fun _ => sq_nonneg _
      unfold variance at h₁
      linarith only [h₁,h.rightPool e,mul_nonneg hn (mul_nonneg hq.le hμ),
        mul_nonneg hn (mul_le_mul_of_nonneg_right hp.1 hν |> sub_nonneg.mpr)]
  · intro hx
    cases e : d.plus
    · rfl
    simp [ordered,e] at ho
    exact (hx.not_ge ho).elim
  · intro hx
    cases e : d.plus
    · simp [ordered,e] at ho
      exact (hx.not_ge ho).elim
    rfl

theorem Scaled.fit (h : d.Scaled n m depthZ c) (hp : p ∈ Icc d.s.l d.u)
    (hw : w = p*(1-p)+variance μ ν p) (hv : 0 < variance μ ν p)
    (hh : H ≤ 0) (hh' : H^2 ≤ c) (ho : ordered d.plus (second μ) (second ν))
    (hf : need d.plus μ ν p ≤ d.τ*w) :
    d.Fits n μ ν p (√w*depthZ) (H*√w) := by
  exact h.realize (by nlinarith [sq_nonneg (p-1/2)]) hp hw hv hh hh' ho hf

theorem Compact.fit (h : d.Compact n m depthZ c) (hu : d.u ≤ 1/2) (hp : p ∈ Icc d.s.l d.u)
    (hw : w = p*(1-p)+variance μ ν p) (hv : 0 < variance μ ν p)
    (hh : H ≤ 0) (hh' : H^2 ≤ c) (ho : ordered d.plus (second μ) (second ν))
    (hf : need d.plus μ ν p ≤ d.τ*w) :
    d.Fits n μ ν p (√w*depthZ) (H*√w) := by
  apply h.realize _ hp hw hv hh hh' ho hf
  nlinarith only [mul_nonneg (sub_nonneg.mpr hp.2)
    (show 0 ≤ 1-p-d.u by linarith [hp.2])]

end Zolotarev.Cut.LocalRow
