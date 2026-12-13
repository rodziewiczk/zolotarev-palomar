module

public import Proof.TailIntegral

@[expose] public section

/-! The cost of the exterior, in the unnormalized integral. -/
noncomputable section
namespace Zolotarev.Projection
open Real Set
variable {v y p z : ℝ}
open Seven.Comparison BerryEsseen
open Seven.Direct (gen phaseAt)
variable {u s w : ℝ} {n : ℕ}
open Filter MeasureTheory
open scoped Topology

def tailPrice (n : ℕ) (v : ℝ) :=
  (π-2)*radius n v*(2*rim n v) +
  (0.21+width n v*(4+4*(n:ℝ)*v)/24)*exp (-2*(n:ℝ)*v)

def tailWave (n : ℕ) (v u : ℝ) :=
  (flatTail n v u + bellTail (width n v) u)/(2*π)

lemma tail_integral (hn : 19 ≤ n) (hv : 0.13 ≤ v) :
    IntegrableOn (tailWave n v) (Ioi (2*radius n v)) ∧
    (∫ u in Ioi (2*radius n v), tailWave n v u) = tailPrice n v/(2*π) := by
  have hr := radius_floor hn hv
  have hp : 0 < v := by linarith
  obtain ⟨hb,eb⟩ := bell_integral (width_pos hn hp).le (show 0 ≤ 2*radius n v by linarith)
  obtain ⟨hf,ef⟩ := flat_integral n v
  refine ⟨(hf.add hb).div_const _,?_⟩
  unfold tailWave tailPrice
  have hsq : (2*radius n v)^2 = 4*(n:ℝ)*v := by
    rw [radius,mul_pow,sq_sqrt (by positivity)]
    ring
  rw [integral_div,integral_add hf hb,ef,eb,hsq,show -(4*(n:ℝ)*v)/2 = -2*(n:ℝ)*v by ring]

lemma narrow (hn : 19 ≤ n) (hv : 0.13 ≤ v) : width n v ≤ 0.64 := by
  have hn' : 19 ≤ (n:ℝ) := by exact_mod_cast hn
  have hr : 1.5625 ≤ radius n v := le_sqrt_of_sq_le (by nlinarith)
  change 1 / radius n v ≤ _
  rw [div_le_iff₀ (by linarith : 0 < radius n v)]
  linarith

end Zolotarev.Projection
