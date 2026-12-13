module

public import Proof.ArcSigned

@[expose] public section

/-! Convexity of the strict sublevel set follows by writing the
positive-part square as the supremum of its supporting lines. -/

noncomputable section
namespace Zolotarev.Arc
open Real MeasureTheory Set Seven.Direct Seven.Direct.Grid Seven.Tariff Seven.Comparison
variable {p i j k l r e : ℕ} {u t U : ℝ} {b : Bool}


def ClosedUnderMix (P : ℝ → ℝ → Prop) : Prop :=
  ∀ {a b x y u v s t : ℝ}, 0 ≤ a → 0 ≤ b → a+b=1 → P x y → P u v →
    s ≤ a*x+b*u → t ≤ a*y+b*v → P s t

def criterion (q : Test) (x y : ℝ) :=
  Joint.test q.low q.tau (8*x) (8*y) < 0

lemma linear_mix (c : ℝ) : ClosedUnderMix (fun x _ => x < c) := by
  intro a b x y u v s t ha hb hs hx hu h _
  exact lt_of_le_of_lt h ((strict_mix ha hb hs hx hu).trans_le (by rw [← add_mul,hs,one_mul]))

lemma joint_mix (q : Test) : ClosedUnderMix (criterion q) := by
  intro a b x y u v s t ha hb hs hx hu h k
  unfold criterion at hx hu ⊢
  refine lt_of_le_of_lt (Joint.monotone q.pos
    (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 8))
    (mul_le_mul_of_nonneg_left k (by norm_num : (0:ℝ) ≤ 8))) ?_
  obtain ⟨z,hz,he⟩ := Joint.contact q.low q.tau (8*(a*x+b*u)) (8*(a*y+b*v))
  have hl := (Joint.support q.pos z hz).trans_lt hx
  have hr := (Joint.support q.pos z hz).trans_lt hu
  rw [he]
  have hw := strict_mix ha hb hs hl hr
  simp only [mul_zero,add_zero] at hw
  refine lt_of_eq_of_lt ?_ hw
  have hp := q.pos
  field_simp
  linear_combination (4*q.tau*q.low+2*z*(q.low+q.tau)+z^2)*hs

def pairAt (m w : Model) (P : ℝ → ℝ → Prop) (x y E : ℝ) : Prop :=
  P (surface m false x y + E) (surface w true x y + E)

lemma interpolate {P : ℝ → ℝ → Prop} (hc : ClosedUnderMix P)
    {m w : Model} (hm : m.n ≤ 4) (hw : w.n ≤ 4)
    {L H I J : ℝ} (hL : L ∈ band) (hH : H ∈ band)
    (hp : u ∈ Icc L H) (ht : t ∈ Icc I J)
    (h : ∀ p : ℝ, p=L ∨ p=H → ∀ v : ℝ, v=I ∨ v=J →
       pairAt m w P p v ((144*(H-L)^2+6*(J-I)^2)/4)) :
    P (surface m false u t) (surface w true u t) := by
  obtain ⟨a,d,ha,hd,hs,hx⟩ := interior_weights hp
  obtain ⟨f,g,hf,hg,hz,hy⟩ := interior_weights ht
  have edge (p : ℝ) (hb : p ∈ band) (he : p=L ∨ p=H) :
      pairAt m w P p t (144*(H-L)^2/4) := by
    have mid (v : Model) (b : Bool) := surface_t v b hb I (mem_univ _) J (mem_univ _) f g hf hg hz
    simp only [← hy] at mid
    refine hc hf hg hz (h p he I (Or.inl rfl)) (h p he J (Or.inr rfl)) ?_ ?_
    · linarith only [mid m false,congrArg (fun w : ℝ => w*(144*(H-L)^2+6*(J-I)^2)) hz]
    · linarith only [mid w true,congrArg (fun w : ℝ => w*(144*(H-L)^2+6*(J-I)^2)) hz]
  have mid (v : Model) (b : Bool) (hv : v.n ≤ 4) := surface_p v b hv t L hL H hH a d ha hd hs
  simp only [← hx] at mid
  refine hc ha hd hs (edge L hL (Or.inl rfl)) (edge H hH (Or.inr rfl)) ?_ ?_
  · linarith only [mid m false hm,congrArg (fun w : ℝ => w*(144*(H-L)^2)) hs]
  · linarith only [mid w true hw,congrArg (fun w : ℝ => w*(144*(H-L)^2)) hs]

end Zolotarev.Arc
