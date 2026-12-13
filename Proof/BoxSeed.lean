module

public import Proof.BoxProduct

@[expose] public section

/-! Regular coordinates for an exponential and its first divided difference. -/
namespace Zolotarev.Projection
open Real Seven.FP

structure PairBox where
  e : Box
  d : Box

def Box.seed (I : Box) : PairBox :=
  let l := (Box.one.sub I).pl
  let h := ((Box.one.sub I).add (I.square.mulN 2)).ph
  ⟨Box.pos l h,Box.pos (min M l) (max M h)⟩

structure ExpEnc (x : ℝ) (P : PairBox) : Prop where
  rad : Enc (exp (-x)) P.e
  diff : ∃ t : ℝ, 0 ≤ t ∧ Enc t P.d ∧ 1-exp (-x) = x*t

variable {x y : ℝ} {a b k : ℕ} {I J : Box}
lemma exp_linear (hx : -(1/2:ℝ) ≤ x) :
    1-x ≤ exp (-x) ∧ exp (-x) ≤ 1-x+2*x^2 := by
  constructor
  · linarith only [add_one_le_exp (-x)]
  have he : exp (-x)*(1+x) ≤ 1 := by
    rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
    linarith only [add_one_le_exp x]
  apply le_of_mul_le_mul_right _ (show 0 < 1+x by linarith)
  linarith only [he,mul_nonneg (sq_nonneg x) (show 0 ≤ 1+2*x by linarith)]

lemma encSpan (hl : Dn y a) (hh : Up y b) (hx : x ∈ Set.Icc (min 1 y) (max 1 y)) :
    Enc x (Box.pos (min M a) (max M b)) := by
  have hm : val (min M a) ≤ val M :=
    div_le_div_of_nonneg_right (by exact_mod_cast min_le_left M a) mp.le
  have hn : val M ≤ val (max M b) :=
    div_le_div_of_nonneg_right (by exact_mod_cast le_max_left M b) mp.le
  rw [valM] at hm hn
  apply encPos
  · exact le_trans (le_min hm (le_trans (div_le_div_of_nonneg_right
      (by exact_mod_cast min_le_right M a) mp.le) hl)) hx.1
  · exact ⟨(le_min zero_le_one hh.1).trans hx.1,
      hx.2.trans (max_le hn (hh.2.trans (div_le_div_of_nonneg_right
        (by exact_mod_cast le_max_right M b) mp.le)))⟩

theorem Enc.seed (h : Enc x I) (hx : -(1/2:ℝ) ≤ x) : ExpEnc x I.seed := by
  obtain ⟨h₁,h₂⟩ := exp_linear hx
  have he := (exp_pos (-x)).le
  have hl : Dn (exp (-x)) (Box.one.sub I).pl := by
    rw [Dn,Box.pl,valSub]
    exact max_le ((encOne.sub h).lo.trans h₁) he
  have hu : Up (exp (-x)) ((Box.one.sub I).add (I.square.mulN 2)).ph := by
    have hu := (encOne.sub h).add (h.square.mulN 2)
    norm_num only [Nat.cast_ofNat] at hu
    exact (hu.high (he.trans h₂)).mono he h₂
  refine ⟨encPos hl hu,?_⟩
  have hf : x*exp (-x) ≤ 1-exp (-x) := by
    have hq := mul_le_mul_of_nonneg_right (add_one_le_exp x) he
    rw [← exp_add,add_neg_cancel,exp_zero] at hq
    linarith only [hq]
  rcases lt_trichotomy x 0 with ht|ht|ht
  · have hb : (1-exp (-x))/x ∈ Set.Icc (min 1 (exp (-x))) (max 1 (exp (-x))) := by
      exact ⟨(min_le_left _ _).trans ((le_div_iff_of_neg ht).mpr (by linarith)),
        ((div_le_iff_of_neg ht).mpr (by linarith only [hf])).trans (le_max_right _ _)⟩
    exact ⟨_,(le_min zero_le_one he).trans hb.1,encSpan hl hu hb,(mul_div_cancel₀ _ ht.ne).symm⟩
  · exact ⟨1,zero_le_one,encSpan hl hu ⟨min_le_left _ _,le_max_left _ _⟩,by simp [ht]⟩
  · have hb : (1-exp (-x))/x ∈ Set.Icc (min 1 (exp (-x))) (max 1 (exp (-x))) := by
      exact ⟨(min_le_right _ _).trans ((le_div_iff₀ ht).mpr (by linarith only [hf])),
        ((div_le_iff₀ ht).mpr (by linarith)).trans (le_max_left _ _)⟩
    exact ⟨_,(le_min zero_le_one he).trans hb.1,encSpan hl hu hb,(mul_div_cancel₀ _ ht.ne').symm⟩

end Zolotarev.Projection
