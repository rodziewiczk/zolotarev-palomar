module

public import Proof.TailDecay

@[expose] public section

/-! A single scalar tail bound for a parameter rectangle. -/
noncomputable section
namespace Zolotarev.Projection
open Real Set
variable {v y p z : ℝ}
open Seven.Comparison BerryEsseen
open Seven.Direct (gen phaseAt)
variable {u s w : ℝ} {n : ℕ}
open Filter MeasureTheory
open scoped Topology
variable {m : ℕ} {a b : ℝ}

def tailMax (m : ℕ) (a : ℝ) :=
  1.15*(m*√(m:ℝ)*rim m a) +
  m*((0.21+0.64*(4+4*(m:ℝ)*a)/24)*exp (-2*(m:ℝ)*a))

lemma bell_decrease (hm : 19 ≤ m) (hn : m ≤ n) (ha : 0.13 ≤ a)
    (hv : a ≤ v) :
    n*((0.21+width n v*(4+4*(n:ℝ)*v)/24)*exp (-2*(n:ℝ)*v)) ≤
    m*((0.21+0.64*(4+4*(m:ℝ)*a)/24)*exp (-2*(m:ℝ)*a)) := by
  let T := (n:ℝ)*v
  let t := (m:ℝ)*a
  let f := exp (T-t)
  have hm' : 19 ≤ (m:ℝ) := by exact_mod_cast hm
  have hn' : (m:ℝ) ≤ n := by exact_mod_cast hn
  have ha' : 0 < a := by linarith
  have hv' : 0 < v := by linarith
  have ht : 1 ≤ t := by unfold t; nlinarith
  have hT : t ≤ T := mul_le_mul hn' hv ha'.le (by positivity)
  have hf : T-t+1 ≤ f := add_one_le_exp _
  have hx : T ≤ t*f := by nlinarith only [ht,hT,hf]
  have hy : (n:ℝ) ≤ m*f := by
    apply le_of_mul_le_mul_right _ ha'
    have h := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) n)
    unfold T t at hx
    linarith only [hx,h]
  have hw := narrow (hm.trans hn) (ha.trans hv)
  have hz : (0.21+width n v*(4+4*(n:ℝ)*v)/24) ≤ (0.21+0.64*(4+4*(m:ℝ)*a)/24)*f := by
    have hh := mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ 4+4*(n:ℝ)*v)
    unfold T t at hx hT hf
    linarith only [hx,hT,hf,hh]
  have hw' := width_pos (hm.trans hn) hv'
  have hf' : 0 < f := exp_pos _
  apply le_trans (mul_le_mul hy (mul_le_mul_of_nonneg_right hz
    (exp_pos (-2*(n:ℝ)*v)).le) (by positivity) (by positivity))
  have he : f*f*exp (-2*(n:ℝ)*v) = exp (-2*(m:ℝ)*a) := by
    unfold f T t
    rw [← exp_add,← exp_add]
    ring_nf
  rw [← he]
  exact le_of_eq (by ring)

lemma tail_maximum (hm : 19 ≤ m) (hn : m ≤ n) (ha : 0.13 ≤ a)
    (hv : v ∈ Icc a (1/4)) : (n:ℝ)*tailPrice n v ≤ tailMax m a := by
  rw [tailPrice, mul_add]
  exact add_le_add (flat_decrease hm hn ha hv) (bell_decrease hm hn ha hv.1)

end Zolotarev.Projection
