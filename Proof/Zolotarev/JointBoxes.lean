module

public import Proof.Zolotarev.Bernstein

@[expose] public section

/-!
The thirteen joint sign tests. A certificate consists of two upper
surfaces in a common Bernstein basis, with a strict coefficient test.
This file proves the implication of the tests with their actual endpoints.
-/

noncomputable section
namespace Zolotarev.Joint

open Set Bernstein

def unit (l r x : ℝ) := (x-l)/(r-l)

lemma unit_mem {l r x : ℝ} (h : x ∈ Icc l r) (hl : l < r) :
    unit l r x ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr hl.le),
    (div_le_one (sub_pos.mpr hl)).mpr (by linarith [h.2])⟩

def certificate (U V a B r x₀ p u pl ph ul uh : ℝ) :=
  p ∈ Icc pl ph → u ∈ Icc ul uh →
  ∃ (m n : ℕ) (f g : ℕ → ℕ → ℝ),
    U ≤ surface m n f (unit pl ph p) (unit ul uh u) ∧
    V ≤ surface m n g (unit pl ph p) (unit ul uh u) ∧
    ∀ i ≤ m, ∀ j ≤ n,
      test (floor a r x₀) (threshold a r B) (f i j) (g i j) < 0

def split (U V a B r x₀ p u pl ph : ℝ) :=
  certificate U V a B r x₀ p u pl ph 0 0.415 ∧
  certificate U V a B r x₀ p u pl ph 0.415 0.58

def narrow (U V a B x : ℝ) :=
  a*x + (max (Real.sqrt (U-V) - B*x) 0)^2 ≤ U

variable {U V a B r x₀ x p u pl ph ul uh : ℝ}

theorem certificate.bound (hc : certificate U V a B r x₀ p u pl ph ul uh)
    (hp : p ∈ Icc pl ph) (hu : u ∈ Icc ul uh) (hp' : pl < ph) (hu' : ul < uh)
    (hV : V ≤ U) (ha : 0 < a) (hb : 0 < B) (hr : r ∈ Ioc (0:ℝ) 1)
    (h₀ : 0 ≤ x₀) (h : narrow U V a B x) : x < x₀ := by
  obtain ⟨m,n,f,g,hf,hg,ht⟩ := hc hp hu
  by_contra! hh
  have he := joint_surface (threshold_pos ha hr.1 hb)
    (unit_mem hp hp') (unit_mem hu hu') hf hg ht
  exact (not_le_of_gt he) (joint ha hb hr hV hh h₀ h)

theorem split.bound (hc : split U V a B r x₀ p u pl ph)
    (hp : p ∈ Icc pl ph) (hu : u ∈ Icc (0:ℝ) 0.58) (hp' : pl < ph)
    (hV : V ≤ U) (ha : 0 < a) (hb : 0 < B) (hr : r ∈ Ioc (0:ℝ) 1)
    (h₀ : 0 ≤ x₀) (h : narrow U V a B x) : x < x₀ := by
  rcases le_total u 0.415 with hu'|hu'
  · exact hc.1.bound hp ⟨hu.1,hu'⟩ hp' (by norm_num) hV ha hb hr h₀ h
  · exact hc.2.bound hp ⟨hu',hu.2⟩ hp' (by norm_num) hV ha hb hr h₀ h

structure First (U V p u : ℝ) : Prop where
  left : split U V 0.10 1.09 1 0 p u 0.324 0.35
  center : split U V 0.10 1.09 0.8 0.22 p u 0.35 0.39
  right : split U V 0.10 1.09 1 0 p u 0.39 0.49

structure Second (U V p u : ℝ) : Prop where
  left : split U V 0.126 1.01 1 0 p u 0.35 0.355
  right : split U V 0.126 1.01 1 0 p u 0.365 0.39
  low : certificate U V 0.126 1.01 1 0 p u 0.355 0.365 0 0.40
  center : certificate U V 0.126 1.01 0.8 0.04 p u 0.355 0.365 0.40 0.45
  high : certificate U V 0.126 1.01 1 0 p u 0.355 0.365 0.45 0.58

theorem First.bound (hc : First U V p u) (hp : p ∈ Icc (0.324:ℝ) 0.49)
    (hu : u ∈ Icc (0:ℝ) 0.58) (hV : V ≤ U) (hx : 0 ≤ x) (h : narrow U V 0.10 1.09 x) :
    p ∈ Ioo (0.35:ℝ) 0.39 ∧ x < 0.22 := by
  have hh : 0.35 < p := by
    by_contra! hh
    exact (not_lt.mpr hx) (hc.left.bound ⟨hp.1,hh⟩ hu (by norm_num) hV
      (by norm_num) (by norm_num) (by norm_num) le_rfl h)
  have he : p < 0.39 := by
    by_contra! he
    exact (not_lt.mpr hx) (hc.right.bound ⟨he,hp.2⟩ hu (by norm_num) hV
      (by norm_num) (by norm_num) (by norm_num) le_rfl h)
  exact ⟨⟨hh,he⟩,hc.center.bound ⟨hh.le,he.le⟩ hu (by norm_num) hV
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h⟩

theorem Second.bound (hc : Second U V p u) (hp : p ∈ Icc (0.35:ℝ) 0.39)
    (hu : u ∈ Icc (0:ℝ) 0.58) (hV : V ≤ U) (hx : 0 ≤ x) (h : narrow U V 0.126 1.01 x) :
    p ∈ Ioo (0.355:ℝ) 0.365 ∧ u ∈ Ioo (0.40:ℝ) 0.45 ∧ x < 0.04 := by
  have hh : 0.355 < p := by
    by_contra! hh
    exact (not_lt.mpr hx) (hc.left.bound ⟨hp.1,hh⟩ hu (by norm_num) hV
      (by norm_num) (by norm_num) (by norm_num) le_rfl h)
  have he : p < 0.365 := by
    by_contra! he
    exact (not_lt.mpr hx) (hc.right.bound ⟨he,hp.2⟩ hu (by norm_num) hV
      (by norm_num) (by norm_num) (by norm_num) le_rfl h)
  have hp' : p ∈ Icc (0.355:ℝ) 0.365 := ⟨hh.le,he.le⟩
  have hl : 0.40 < u := by
    by_contra! hl
    exact (not_lt.mpr hx) (hc.low.bound hp' ⟨hu.1,hl⟩ (by norm_num) (by norm_num) hV
      (by norm_num) (by norm_num) (by norm_num) le_rfl h)
  have hr : u < 0.45 := by
    by_contra! hr
    exact (not_lt.mpr hx) (hc.high.bound hp' ⟨hr,hu.2⟩ (by norm_num) (by norm_num) hV
      (by norm_num) (by norm_num) (by norm_num) le_rfl h)
  exact ⟨⟨hh,he⟩,⟨hl,hr⟩,hc.center.bound hp' ⟨hl.le,hr.le⟩ (by norm_num)
    (by norm_num) hV (by norm_num) (by norm_num) (by norm_num) (by norm_num) h⟩

end Zolotarev.Joint
