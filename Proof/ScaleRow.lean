module

public import Proof.Zolotarev.FixedRow

@[expose] public section

/-! The local comparison is monotone in sample size at fixed distributions
of the two groups and fixed raw displacement. Scale the variance bounds
linearly and the square root bounds by the square root of the ratio. -/

noncomputable section
namespace Zolotarev.Cut.LocalRow

open Real Set MeasureTheory

def enlarge (d : LocalRow) (w : ℝ) : LocalRow :=
  { d with S := w^2*d.S, V := w^2*d.V, Y := w*d.Y, Z := w*d.Z }

variable {N n : ℕ} {m w : ℝ} {μ ν : Measure ℝ} {p y r : ℝ} {d : LocalRow}

lemma Fits.enlarge (f : d.Fits N μ ν p y r) (he : (n:ℝ) = w^2*N) :
    (d.enlarge w).Fits n μ ν p y r := by
  refine ⟨f.prob,f.cut,f.pos,f.rel,?_,?_,?_,f.left,f.right⟩ <;>
    simp only [LocalRow.enlarge,he,mul_assoc]
  · exact mul_le_mul_of_nonneg_left f.overall (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_left f.low (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_left f.high (sq_nonneg _)

lemma cap_enlarge (h : d.Safe N m) (hm : 1 ≤ w) (hc : 1/10 ≤ d.u-d.α) :
    (d.enlarge w).cap (w*m) ≤ w^2*d.cap m := by
  have hp := h.positive
  have hw : 1 ≤ w^2 := by nlinarith
  have ht := mul_nonneg (show 0 ≤ d.R by linarith [h.radius.1])
    (show 0 ≤ d.R+(d.u-d.α)-1/2 by linarith [h.radius.1])
  have ha : (7/200)/(w*m)^2 ≤ w^2*((7/200)/m^2) := by
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hw)
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by rw [mul_pow]; exact le_mul_of_one_le_left (sq_nonneg _) hw)
  simp only [cap,enlarge]
  linarith only [ha,le_mul_of_one_le_left ht hw]

theorem Safe.enlarge (h : d.Safe N m) (hn : N ≤ n)
    (he : (n:ℝ) = w^2*N) (hw : 1 ≤ w) (hS : 0 ≤ d.S) (hc : 1/10 ≤ d.u-d.α) :
    (d.enlarge w).Safe n (w*m) := by
  have hm := h.positive
  have hw' : 0 < w := by linarith
  have hw₂ : 1 ≤ w^2 := by nlinarith
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := h.size; omega)
  have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
  have ht : 0 < (n:ℝ) := hN.trans_le hn'
  have hu : 0 < 1-d.u := by linarith [h.hi]
  have hl : 0 < d.s.l := by linarith [h.lo]
  have hv := hS.trans h.larger
  have haux (a : ℝ) (ha : 0 < a) :
      (w*d.Y+w*d.Z)/(n*a) ≤ (d.Y+d.Z)/(N*a) := by
    rw [he,← mul_add,mul_assoc]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show w ≤ w^2 by nlinarith) (add_nonneg h.y h.z)) (by positivity)).trans
      (le_of_eq (mul_div_mul_left _ _ (by positivity)))
  have hs (x : ℝ) (hx : 0 ≤ x) : w^2*x/n/(5*(w*m)) ≤ x/N/(5*m) := by
    rw [he,mul_div_mul_left _ _ (by positivity : w^2 ≠ 0)]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  refine ⟨h.good,h.size.trans hn,by positivity,?_,h.lo,h.hi,h.span,h.top,h.gap,h.t,
    ⟨h.radius.1,h.radius.2.trans (by linarith)⟩,mul_nonneg hw'.le h.y,mul_nonneg hw'.le h.z,
    ?_,?_,?_,h.scale,h.growth,h.price,?_,?_,?_,(hs _ hS).trans h.lowVar,
    (hs _ hv).trans h.highVar,mul_le_mul_of_nonneg_left h.larger (sq_nonneg _),
    h.low,h.high,?_,?_⟩
  · rw [mul_pow,he,mul_assoc]
    exact mul_le_mul_of_nonneg_left h.floor (sq_nonneg _)
  · simp only [LocalRow.enlarge,mul_pow]
    linarith only [mul_le_mul_of_nonneg_left h.y2 (sq_nonneg w),hw₂]
  · simp only [LocalRow.enlarge,mul_pow]
    linarith only [mul_le_mul_of_nonneg_left h.z2 (sq_nonneg w),
      le_mul_of_one_le_left (sq_nonneg d.R) hw₂]
  · refine le_trans h.gain (sub_le_sub_left ?_ _)
    simp only [LocalRow.enlarge,mul_pow]
    rw [show 2*(w^2*m^2) = w^2*(2*m^2) by ring]
    refine (div_le_div_of_nonneg_right ?_ (by positivity)).trans
      (le_of_eq (mul_div_mul_left _ _ (show w^2 ≠ 0 by positivity)))
    linarith only [le_mul_of_one_le_left (sq_nonneg d.R) hw₂]
  · simp only [LocalRow.enlarge]
    linarith only [h.first,haux _ hu]
  · simp only [LocalRow.enlarge]
    linarith only [h.second,haux _ hl]
  · simp only [LocalRow.enlarge]
    linarith only [h.third,haux _ hl]
  · intro flag
    refine lt_of_le_of_lt ?_ (h.left flag)
    change (d.enlarge w).cap (w*m)/(2*n*(1-d.u)) ≤ _
    rw [he,show 2*(w^2*N)*(1-d.u) = w^2*(2*N*(1-d.u)) by ring]
    exact (div_le_div_of_nonneg_right (cap_enlarge h hw hc) (by positivity)).trans
      (le_of_eq (mul_div_mul_left _ _ (by positivity)))
  · intro flag
    refine lt_of_le_of_lt ?_ (h.right flag)
    simp only [LocalRow.enlarge]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)

theorem enlarge_to (h : d.Safe N m) (f : d.Fits N μ ν p y r) (hn : N ≤ n) :
    ∃ (e : LocalRow) (a : ℝ), e.Safe n a ∧ e.Fits n μ ν p y r := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := h.size; omega)
  let w := √((n:ℝ)/N)
  have hw : 1 ≤ w := le_sqrt_of_sq_le (by rw [one_pow,le_div_iff₀ hN,one_mul]; exact_mod_cast hn)
  have he : (n:ℝ) = w^2*N := by
    rw [show w^2 = (n:ℝ)/N from sq_sqrt (by positivity),div_mul_cancel₀ _ hN.ne']
  have hs : 0 ≤ d.S := le_trans (mul_nonneg hN.le
    (show 0 ≤ second μ from integral_nonneg fun _ => sq_nonneg _)) f.low
  exact ⟨_,_,h.enlarge hn he hw hs (by linarith [h.gap,f.cut.1,f.cut.2,f.prob.1,f.prob.2]),
    f.enlarge he⟩

end Zolotarev.Cut.LocalRow
