module

public import Proof.SevenIntegratedWave
public import Proof.SevenGridW

@[expose] public section

/-! On the reflected part the phase still has powers of 2s, while
the regular factor has powers of 2(1-s). Integration by parts leaves
the total degree unchanged and lowers the second exponent. -/

noncomputable section
namespace Zolotarev.Arc

open MeasureTheory Set Real BerryEsseen Seven.Direct Seven.Comparison
open Seven.Direct.Grid

variable {s x : ℝ} {a k : ℕ}

def endpoint (full : Bool) : ℝ := if full then 1 else 2/3

def arc (full : Bool) := Ioo (1/2:ℝ) (endpoint full)

def mixed (a k : ℕ) (s : ℝ) := (2*(1-s))^a*(2*s)^k

def moment (full : Bool) (a k : ℕ) := ∫ s in arc full, mixed a k s

variable (full : Bool)

lemma limits : 1/2 < endpoint full ∧ endpoint full ≤ 1 := by
  cases full <;> norm_num [endpoint]

lemma integrable_arc {f : ℝ → ℝ} (hf : Continuous f) : IntegrableOn f (arc full) :=
  (hf.integrableOn_Icc).mono_set Ioo_subset_Icc_self

lemma mixed_int (a k : ℕ) : IntegrableOn (mixed a k) (arc full) :=
  integrable_arc full (by unfold mixed; fun_prop)

lemma moment_nn (a k : ℕ) : 0 ≤ moment full a k := by
  apply setIntegral_nonneg measurableSet_Ioo
  intro s hs
  have ht := limits full
  have h : 0 ≤ 1-s := by linarith [hs.2]
  have h' : 0 ≤ s := by linarith [hs.1]
  unfold mixed
  positivity

lemma parts (a k : ℕ) :
    2*(k+1:ℝ)*moment full a k =
      mixed a (k+1) (endpoint full) - 1 + 2*a*moment full (a-1) (k+1) := by
  let f := mixed a (k+1)
  let g (s : ℝ) := 2*(k+1:ℝ)*mixed a k s-2*a*mixed (a-1) (k+1) s
  have hg : Continuous g := by unfold g mixed; fun_prop
  have hd (s : ℝ) : HasDerivAt f (g s) s := by
    have hu := ((((hasDerivAt_id' s).const_sub 1).const_mul 2).pow a).mul
      (((hasDerivAt_id' s).const_mul 2).pow (k+1))
    unfold f g mixed
    convert hu using 1
    push_cast
    simp only [Pi.pow_apply]
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 1/2) (b := endpoint full) (fun s _ => hd s) (hg.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le (limits full).1.le,integral_Ioc_eq_integral_Ioo] at he
  have hb : f (1/2) = 1 := by norm_num [f,mixed]
  rw [hb] at he
  change (∫ s in arc full, 2*(k+1:ℝ)*mixed a k s-2*a*mixed (a-1) (k+1) s) =
    mixed a (k+1) (endpoint full) - 1 at he
  rw [integral_sub ((mixed_int full a k).const_mul _)
    ((mixed_int full (a-1) (k+1)).const_mul _),integral_const_mul,integral_const_mul] at he
  unfold moment
  linarith only [he]

end Zolotarev.Arc
