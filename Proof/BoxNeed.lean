module

public import Proof.BoxPanel

@[expose] public section

/-! A common quantity for the two panel estimates. Its coefficient in
the integral is w² in the central case and one elsewhere. -/
namespace Zolotarev.Projection
open Real Seven.FP Set
variable {v y z X d Y : ℝ} {I J A B : Box} {P : Point}
variable {u p w : ℝ} {U W : Box} {mode : Bool}
variable {n : ℕ}

noncomputable def leadWave (mode : Bool) (d u : ℝ) :=
  if mode then exp (-u^2/2)*leading d (u^2) else 0

noncomputable def weight (mode : Bool) (w : ℝ) := if mode then w^2 else 1

noncomputable def need (mode : Bool) (n : ℕ) (p v w u : ℝ) :=
  if w*u ≤ 2 then
    (2*π*envelope n p v w u-leadWave mode (1-2*p) u)/weight mode w
  else 0

lemma weight_pos (hw : 0 < w) (mode : Bool) : 0 < weight mode w := by
  cases mode <;> simp only [weight,Bool.false_eq_true,ite_false,ite_true] <;> positivity

lemma lead_nonneg (hm : mode = true → 0 ≤ d) (u : ℝ) : 0 ≤ leadWave mode d u := by
  unfold leadWave leading
  split
  · have := hm ‹_›
    positivity
  · exact le_rfl

theorem main_bound (hn : 19 ≤ n) (hv : v ∈ Icc (0.13:ℝ) (1/4)) (he : v = p*(1-p))
    (hw : w = width n v) (hu : u ∈ Ioc (0:ℝ) 12) (hy : w*u ≤ 2)
    (hj : Enc (1-2*p) J) (hb : Enc w W) (ha : Enc u U) (hm : mode = true → 0 ≤ 1-2*p) :
    Below (need mode n p v w u) (mainRoof mode J W U) := by
  have hw' : 0 < w := hw.symm ▸ width_pos hn (by linarith only [hv.1])
  have hu' := hu.1
  obtain ⟨P,hP,hE⟩ := point hn he hv hw hu' hy
  have hi : Enc (1-4*v) J.square := by
    rw [show 1-4*v = (1-2*p)^2 by rw [he];ring]
    exact hj.square
  have hx : u^2 ∈ Icc (0:ℝ) 144 := ⟨sq_nonneg _,by nlinarith only [hu',hu.2]⟩
  have ht := inner_angle ha hb hu'.le hw'.le hy
  have hf := frame_ok hP hv hx ⟨mul_pos hw' hu',hy⟩ hi hj ha.square ht
  have hs := shade ha
  rw [need,ite_eq_left hy,hE,mul_div_cancel₀ _ (show (2:ℝ)*π ≠ 0 by positivity)]
  cases mode
  · have hd := hf.direct hP hj ha.square ht.square hx.1
    rw [leadWave,weight,ite_eq_right (by decide),ite_eq_right (by decide),sub_zero,div_one,mul_comm]
    exact hd.prod hs (exp_pos _).le
  · let F := frame J.square J U.square ((U.times W).upto (2*M))
    let c := F.correction J U.square ((U.times W).upto (2*M)).square
    have hc := hf.correction hP hj ha.square ht.square (hm rfl) hx.1 hy
    have hd := (show Below c.value c from le_rfl).prod (ha.square.times hs hx.1 (exp_pos _).le)
      (by positivity)
    apply hd.mono
    rw [leadWave,weight,ite_eq_left rfl,ite_eq_left rfl,div_le_iff₀ (by positivity)]
    change _ ≤ leading _ _ + _ * c.value at hc
    linarith only [mul_le_mul_of_nonneg_left hc (exp_pos (-u^2/2)).le]

end Zolotarev.Projection
