module

public import Proof.ArcPass

@[expose] public section

/-! Interpolated alternatives for a single box. A negative criterion
excludes the corresponding hypothesis on the moment excess. -/

noncomputable section
namespace Zolotarev.Arc
open Real MeasureTheory Set Seven.Direct Seven.Direct.Grid Seven.Tariff Seven.Comparison
variable {p i j k l r e : ℕ} {u t U : ℝ} {b : Bool}


lemma p_bounds {a b : ℕ} (h : a*unit ≤ 1000*l ∧ 1000*r ≤ b*unit)
    (hp : u ∈ Icc (point l) (point r)) : u ∈ Icc (a/1000:ℝ) (b/1000) := by
  have ha : (a:ℝ)*unit ≤ 1000*l := by exact_mod_cast h.1
  have hb : (1000:ℝ)*r ≤ b*unit := by exact_mod_cast h.2
  obtain ⟨hl,hr⟩ := hp
  rw [point,div_le_iff₀ unit_pos] at hl
  rw [point,le_div_iff₀ unit_pos] at hr
  constructor <;> apply le_of_mul_le_mul_right _ unit_pos <;> linarith

lemma window_ok {n a b h : ℕ} (hw : window n a b h l r i = true)
    (hp : u ∈ Icc (point l) (point r)) (ht : t ∈ Icc (time i) (time j)) :
    u ∈ Icc (a/1000:ℝ) (b/1000) ∧ n*u-t ≤ (h:ℝ)/1000 := by
  rw [window,decide_eq_true_iff] at hw
  refine ⟨p_bounds ⟨hw.1,hw.2.1⟩ hp,?_⟩
  have ha := hp.2
  have hb := ht.1
  rw [point,le_div_iff₀ unit_pos] at ha
  rw [time,point,sub_le_iff_le_add,div_le_iff₀ unit_pos] at hb
  have hh : (1000:ℝ)*(3*unit+n*r) ≤ 1000*i+h*unit := by exact_mod_cast hw.2.2
  apply le_of_mul_le_mul_right _ unit_pos
  linarith only [hb,hh,mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) n)]

def Result3 (u t : ℝ) := 0 ≤ surface three false u t →
  u ∈ Icc (0.41:ℝ) 0.45 ∧ 3*u-t ≤ 0.40 ∧ surface three false u t < 0.000432

def out (b : Bool) (q : Test) (u t : ℝ) :=
  criterion q (surface (main b) false u t) (surface (other b) true u t)

def Result4 (u t : ℝ) :=
  ∃ b : Bool, out b outer u t ∨
    (u ∈ Icc (0.35:ℝ) 0.39 ∧ out b inner u t ∧
      (out b narrow u t ∨ (u ∈ Icc (0.355:ℝ) 0.365 ∧ 4*u-t ≤ 0.45 ∧ out b last u t)))

lemma box3_ok (hd : Domain l r i j) (h : box3 l r i j = true)
    (hp : u ∈ Icc (point l) (point r)) (ht : t ∈ Icc (time i) (time j)) :
    Result3 u t := by
  intro h₀
  unfold box3 at h
  dsimp only at h
  split at h
  next hw =>
    have hh := window_ok hw hp ht
    have hc := check3 hd hp ht h
    norm_num at hh hc
    exact ⟨by norm_num; exact hh.1,by linarith [hh.2],by linarith⟩
  next =>
    have hc := check3 hd hp ht h
    norm_num at hc
    exact absurd hc (not_lt.mpr h₀)

lemma box4_ok (hd : Domain l r i j) (h : box4 l r i j = true)
    (hp : u ∈ Icc (point l) (point r)) (ht : t ∈ Icc (time i) (time j)) :
    Result4 u t := by
  refine ⟨decide (3*unit < 4*(l+r)),?_⟩
  simp only [box4,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_iff] at h
  rcases h with h|⟨⟨hp',hc⟩,h⟩
  · exact Or.inl (check4 hd hp ht h)
  have he := p_bounds hp' hp
  refine Or.inr ⟨by norm_num at he ⊢; exact he,check4 hd hp ht hc,?_⟩
  rcases h with h|⟨hw,h⟩
  · exact Or.inl (check4 hd hp ht h)
  have hf := window_ok hw hp ht
  exact Or.inr ⟨by norm_num at hf ⊢; exact hf.1,by norm_num at hf; linarith [hf.2],check4 hd hp ht h⟩

end Zolotarev.Arc
