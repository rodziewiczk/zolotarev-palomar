module

public import Proof.SevenMeshPass

@[expose] public section

/-! Convexity of both possible conclusions of a leaf test. -/

noncomputable section
namespace Zolotarev.Seven.Direct.Grid

open Tariff Real MeasureTheory Set Comparison
variable {p i j k l r e : ℕ} {u t U : ℝ} {b : Bool}

variable {q : Tests}

def OK (q : Tests) (mode : Option Bool) (x t : ℝ) : Prop :=
  match mode with
  | none => x < 0
  | some flag => Safe q flag x t

variable {a d x y z s v : ℝ} {mode : Option Bool}

lemma strict_mix {x₀ x₁ y₀ y₁ : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hs : a+d=1)
    (h₀ : x₀ < y₀) (h₁ : x₁ < y₁) : a*x₀+d*x₁ < a*y₀+d*y₁ := by
  rcases eq_or_lt_of_le ha with hh|hh
  · rw [← hh,zero_add] at hs
    rw [← hh,hs]
    linarith
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₀ hh) (mul_le_mul_of_nonneg_left h₁.le hd)

lemma OK.combine (h₀ : OK q mode x s) (h₁ : OK q mode y v)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hs : a+d=1)
    (hz : z ≤ a*x+d*y) (ht : t=a*s+d*v) : OK q mode z t := by
  cases mode with
  | none =>
    rw [OK] at h₀ h₁ ⊢
    linarith only [hz,strict_mix ha hd hs h₀ h₁]
  | some flag =>
    rw [OK,Safe] at h₀ h₁ ⊢
    have hz' := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ (q.factor:ℝ)*1000)
    refine ⟨?_,?_,?_⟩
    · linarith only [hz',congrArg (fun w : ℝ => w*q.height) hs,strict_mix ha hd hs h₀.1 h₁.1]
    · linarith only [hz',congrArg (fun w : ℝ => w*(3*(q.leftSlope:ℝ)-q.leftCost)) hs,
        congrArg (fun w : ℝ => w*q.leftSlope) ht,strict_mix ha hd hs h₀.2.1 h₁.2.1]
    · linarith only [hz',congrArg (fun w : ℝ => w*((q.rightCost flag:ℝ)-3*q.rightSlope flag)) hs,
        congrArg (fun w : ℝ => w*q.rightSlope flag) ht,strict_mix ha hd hs h₀.2.2 h₁.2.2]

lemma interior_weights {L H : ℝ} (hx : x ∈ Icc L H) :
    ∃ a d : ℝ, 0 ≤ a ∧ 0 ≤ d ∧ a+d=1 ∧ x=a*L+d*H := by
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with h|h
  · exact ⟨1,0,by norm_num,by norm_num,by norm_num,by linarith [hx.1,hx.2]⟩
  have hp := sub_pos.mpr h
  exact ⟨(H-x)/(H-L),(x-L)/(H-L),div_nonneg (sub_nonneg.mpr hx.2) hp.le,
    div_nonneg (sub_nonneg.mpr hx.1) hp.le,by field_simp; ring,by field_simp; ring⟩

lemma transfer {L H I J : ℝ} (hL : L ∈ band) (hH : H ∈ band)
    (hp : u ∈ Icc L H) (ht : t ∈ Icc I J)
    (h : ∀ p : ℝ, p=L ∨ p=H → ∀ w : ℝ, w=I ∨ w=J →
       OK q mode (net q.model p w + ((curvature q.model:ℝ)*(H-L)^2+2*(J-I)^2)/4) (axis q p w)) : OK q mode (net q.model u t) (axis q u t) := by
  obtain ⟨a,d,ha,hd,hs,hx⟩ := interior_weights hp
  obtain ⟨f,g,hf,hg,hw,hy⟩ := interior_weights ht
  have edge (p : ℝ) (hb : p ∈ band) (he : p=L ∨ p=H) :
      OK q mode (net q.model p t + (curvature q.model:ℝ)*(H-L)^2/4) (axis q p t) := by
    have hh := net_t q.model hb I (mem_univ _) J (mem_univ _) f g hf hg hw
    rw [← hy] at hh
    refine (h p he I (Or.inl rfl)).combine (h p he J (Or.inr rfl)) hf hg hw ?_ ?_
    · linarith only [hh,congrArg (fun w : ℝ => w*((curvature q.model:ℝ)*(H-L)^2+2*(J-I)^2)) hw]
    · unfold axis
      split
      · linarith only [congrArg (fun z : ℝ => z*(p-3)) hw]
      · exact hy
  have hh := net_p q.model t L hL H hH a d ha hd hs
  rw [← hx] at hh
  refine (edge L hL (Or.inl rfl)).combine (edge H hH (Or.inr rfl)) ha hd hs ?_ ?_
  · linarith only [hh,congrArg (fun w : ℝ => w*((curvature q.model:ℝ)*(H-L)^2)) hs]
  · unfold axis
    split
    · linarith only [hx,hs]
    · linarith only [congrArg (fun w : ℝ => w*t) hs]

end Zolotarev.Seven.Direct.Grid
