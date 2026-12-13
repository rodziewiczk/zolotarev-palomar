module

public import Proof.Zolotarev.Rectangles

@[expose] public section

/-!
Logical reduction used by the rectangular localization test.
The hypotheses explicitly retain the analytic comparison, the derivative
bounds, the supplied upper bounds at vertices and an accepted cover.
This file does not assert that any concrete numerical row has been checked.
-/

noncomputable section
namespace Zolotarev.Grid.Localization

open Set

abbrev Band := Fin 24

def scaleLo (j : Band) : ℝ := 128 / ((j.val : ℝ) + 41)

structure Row where
  n : ℕ
  pLo : ℝ
  pHi : ℝ
  H : ℝ
  delta : ℝ
  c : ℝ
  fee91 : Band → ℝ
  fee75 : Band → ℝ

namespace Row

variable (d : Row)

def start : Rect :=
  ⟨0.14, 0.86, 0.14*d.n - d.H/2, 0.86*d.n + d.H/2⟩

def feasible (p t : ℝ) : Prop := |t-d.n*p| ≤ d.H/2

def target (p t : ℝ) : Prop :=
  p ∈ Icc d.pLo d.pHi ∧ t - d.n*p ∈ Ioo (-0.585) 0.045

def discarded (b : Rect) : Prop :=
  d.H/2 < b.y₀ - d.n*b.x₁ ∨ b.y₁ - d.n*b.x₀ < -d.H/2

def retained (b : Rect) : Prop :=
  d.pLo ≤ b.x₀ ∧ b.x₁ ≤ d.pHi ∧
  -0.585 < b.y₀ - d.n*b.x₁ ∧ b.y₁ - d.n*b.x₀ < 0.045

def test (b : Rect) (U : ℝ → ℝ → ℝ) (pen : ℝ) : Prop :=
  b.bounds 2150 10 U ∧ ∀ x y, b.vertex x y → U x y + b.error 2150 10 < pen

def penalty (fee : Band → ℝ) (lam l a pen : ℝ) : Prop :=
  ∀ j, fee j < d.c ∧ pen ≤ max a ((scaleLo j - l) / lam) * (d.c - fee j)

/-- Upper bounds on the period and matched absolute moment on each
retained rectangle may be computed at its left endpoint. -/
def leaf (U : ℝ → ℝ → ℝ) (ell rho : ℝ → ℝ) (b : Rect) : Prop :=
  d.discarded b ∨ test b U 0 ∨
    (d.retained b ∧ ∃ l B pen,
      (∀ p ∈ Icc b.x₀ b.x₁, ell p ≤ l ∧ rho p ≤ B) ∧
      test b U pen ∧ d.penalty d.fee91 0.91 l (1.32-B) pen ∧
      d.penalty d.fee75 0.75 l d.delta pen)

def bridge (fee : Band → ℝ) (lam L δ value : ℝ) : Prop :=
  ∃ j, fee j < d.c ∧ scaleLo j ≤ L + lam*δ ∧ (d.c - fee j)*δ ≤ value

variable {d} {p t δ : ℝ} {b : Rect}

lemma coordinates (d : Row) (hi : b.inside p t) :
    t - d.n*p ∈ Icc (b.y₀ - d.n*b.x₁) (b.y₁ - d.n*b.x₀) :=
  ⟨sub_le_sub hi.2.1 (mul_le_mul_of_nonneg_left hi.1.2 (by positivity)),
   sub_le_sub hi.2.2 (mul_le_mul_of_nonneg_left hi.1.1 (by positivity))⟩

lemma below_cap {fee : Band → ℝ} {lam L l a pen value : ℝ}
    (hlam : 0 < lam) (hL : L ≤ l)
    (hb : d.bridge fee lam L δ value)
    (hp : d.penalty fee lam l a pen) (hv : value < pen) : δ < a := by
  obtain ⟨j,hfee,hscale,hval⟩ := hb
  by_contra! h
  have he : max a ((scaleLo j - l) / lam) ≤ δ := by
    refine max_le h ((div_le_iff₀ hlam).mpr ?_)
    linarith
  have hk := mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hfee.le)
  exact (not_le_of_gt hv) ((hp j).2.trans (hk.trans (by rwa [mul_comm])))

theorem localize {U : ℝ → ℝ → ℝ} {ell rho : ℝ → ℝ}
    (ht : Rect.Cover (d.leaf U ell rho) d.start)
    (hp : p ∈ Icc (0.14 : ℝ) 0.86) (hf : d.feasible p t) (hd : 0 ≤ δ)
    (hb₁ : d.bridge d.fee91 0.91 (ell p) δ (U p t))
    (hb₂ : rho p + δ < 1.32 → d.bridge d.fee75 0.75 (ell p) δ (U p t)) :
    d.target p t ∧ rho p + δ < 1.32 ∧ δ < d.delta := by
  obtain ⟨hf₁,hf₂⟩ := abs_le.mp hf
  have hi : d.start.inside p t := by
    refine ⟨hp,?_⟩
    change 0.14 * (d.n:ℝ) - d.H/2 ≤ t ∧ t ≤ 0.86*d.n + d.H/2
    constructor <;> linarith [mul_le_mul_of_nonneg_left hp.1 (Nat.cast_nonneg (α := ℝ) d.n),
      mul_le_mul_of_nonneg_left hp.2 (Nat.cast_nonneg (α := ℝ) d.n)]
  obtain ⟨c,hc,hmem⟩ := ht.locate hi
  have hs := d.coordinates hmem
  have hu {pen : ℝ} (h : test c U pen) : U p t < pen :=
    Rect.upper_strict (by norm_num) (by norm_num) h.1 h.2 hmem
  rcases hc with hw | he | ⟨hr,l,B,pen,hbound,hTest,h91,h75⟩
  · rcases hw with h | h <;> linarith [hs.1,hs.2]
  · obtain ⟨j,hj,_,hj'⟩ := hb₁
    exact False.elim ((not_le_of_gt (hu he)) ((mul_nonneg (sub_nonneg.mpr hj.le) hd).trans hj'))
  · have hgoal : d.target p t :=
      ⟨⟨hr.1.trans hmem.1.1, hmem.1.2.trans hr.2.1⟩,
       lt_of_lt_of_le hr.2.2.1 hs.1, lt_of_le_of_lt hs.2 hr.2.2.2⟩
    obtain ⟨hl,hrho⟩ := hbound p hmem.1
    have hr' : rho p + δ < 1.32 := by
      have hh := below_cap (by norm_num) hl hb₁ h91 (hu hTest)
      linarith
    exact ⟨hgoal,hr',below_cap (by norm_num) hl (hb₂ hr') h75 (hu hTest)⟩

end Row
end Zolotarev.Grid.Localization
