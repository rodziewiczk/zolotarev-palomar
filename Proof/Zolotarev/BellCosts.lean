module

public import Proof.Zolotarev.ReferenceBound
public import Proof.Zolotarev.CompareCosts

@[expose] public section

/-!
Scalar allocation of the telescope and replacement costs. Lower bounds
on the row weights suffice, so the positive-part clipping of X₁ is
allowed. This is the link between the Gaussian and cubic calculations.
-/

noncomputable section
namespace Zolotarev.Cut.Rates

open MeasureTheory Set

variable {s : Rates} {n N l q p u m M c x d w : ℝ} {μ ν : Measure ℝ}

structure Cover (s : Rates) (n p m M : ℝ) (μ ν : Measure ℝ) : Prop where
  low : M/(6*n) ≤ (1-p)*(s.X₀-1/6)
  above : M/(6*n) ≤ p*(s.Z₁-1/6)
  below : M/(6*n) ≤ p*(s.X₁+(2/5)/6)
  lowVar : second μ/(5*m) ≤ s.d₀
  highVar : second ν/(5*m) ≤ s.d₁

lemma cover_term (hN : 0 < N) (hn : N ≤ n) (hl : 0 < l) (hp : l ≤ p)
    (hM : 0 ≤ M) (hx : (c+M/(N*l))/6 ≤ x) :
    M/(6*n) ≤ p*(x-c/6) := by
  have hn' := hN.trans_le hn
  have he : M/(6*(N*l)) ≤ x-c/6 := by
    rw [show M/(6*(N*l))=M/(N*l)/6 by ring]
    linarith
  calc
    _ ≤ M/(6*N) := div_le_div_of_nonneg_left hM (by positivity) (by gcongr)
    _ = l*(M/(6*(N*l))) := by field_simp
    _ ≤ _ := mul_le_mul hp he (by positivity) (hl.trans_le hp).le

theorem cover_row (hN : 0 < N) (hn : N ≤ n) (hl : 0 < s.l) (hu : u < 1)
    (hp : p ∈ Icc s.l u) (hM : 0 ≤ M)
    (h₀ : (1+M/(N*(1-u)))/6 ≤ s.X₀) (h₁ : (-2/5+M/(N*s.l))/6 ≤ s.X₁)
    (h₂ : (1+M/(N*s.l))/6 ≤ s.Z₁)
    (hi : second μ/(5*m) ≤ s.d₀) (hj : second ν/(5*m) ≤ s.d₁) :
    s.Cover n p m M μ ν := by
  refine ⟨cover_term hN hn (sub_pos.mpr hu) (sub_le_sub_left hp.2 1) hM h₀,
    cover_term hN hn hl hp.1 hM h₂,?_,hi,hj⟩
  have hh := cover_term hN hn hl hp.1 hM h₁
  linarith

lemma low_paid (h : s.Cover n p m M μ ν) (hp : p ≤ 1) :
    M/(6*n)*cube μ + (1-p)*paid m (second μ) (cube μ/6) ≤
      (1-p)*(s.X₀*cube μ+s.d₀*second μ) := by
  have ht : 0 ≤ cube μ := integral_nonneg (fun _ => by positivity)
  have hs : 0 ≤ second μ := integral_nonneg (fun _ => sq_nonneg _)
  unfold paid
  linear_combination mul_le_mul_of_nonneg_right h.low ht +
    mul_le_mul_of_nonneg_right h.lowVar (mul_nonneg (sub_nonneg.mpr hp) hs)

lemma high_paid (h : s.Cover n p m M μ ν) (hp : 0 ≤ p) (hν : Noise ν) :
    M/(6*n)*cube ν+p*paid m (second ν) (reduced ν) ≤
      p*(s.Z₁*above ν+s.X₁*below ν+s.d₁*second ν) := by
  have ht : 0 ≤ above ν := integral_nonneg (fun _ => pow_nonneg (Match.up_nonneg _) _)
  have hu : 0 ≤ below ν := integral_nonneg (fun _ => pow_nonneg (Match.down_nonneg _) _)
  have hs : 0 ≤ second ν := integral_nonneg (fun _ => sq_nonneg _)
  rw [hν.cube_eq]
  unfold paid reduced
  linear_combination mul_le_mul_of_nonneg_right h.above ht +
    mul_le_mul_of_nonneg_right h.below hu +
    mul_le_mul_of_nonneg_right h.highVar (mul_nonneg hp hs)

theorem covered (h : s.Cover n p m M μ ν) (hp : p ∈ Icc (0:ℝ) 1) (hν : Noise ν)
    (hn : 0 < n) :
    M*(cube μ+cube ν)/6 + n*avg p (paid m (second μ) (cube μ/6))
      (paid m (second ν) (reduced ν)) ≤ n*s.expectedCost μ ν p := by
  have hh := add_le_add (low_paid h hp.2) (high_paid h hp.1 hν)
  rw [show M*(cube μ+cube ν)/6=n*(M/(6*n)*(cube μ+cube ν)) by field_simp]
  unfold avg expectedCost
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith) hn.le

end Zolotarev.Cut.Rates
