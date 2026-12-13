module

public import Proof.SevenRic

@[expose] public section

/-!
The odd Taylor polynomial for 1/x - cot x with x = πr/2.
Coefficients of the residual at the lower endpoint for π are
nonnegative, so the endpoint r = 1 controls the full interval.
-/

noncomputable section
namespace Zolotarev.Seven.Direct

open MeasureTheory Set Real BerryEsseen Comparison Phase Match Filter
open scoped Topology
variable {s x y r t : ℝ}

def reg (r : ℝ) :=
  (523598775596*r^1 +
   86128546333*r^3 +
   20239397141*r^5 +
   4993871077*r^7 +
   1244634645*r^9 +
   310925994*r^11 +
   77717134*r^13 +
   19428390*r^15 +
   4857041*r^17 +
   1214256*r^19 +
   303563*r^21 +
   75890*r^23) / 10^12

def grad (r : ℝ) :=
  (523598775596*1*r^0 +
   86128546333*3*r^2 +
   20239397141*5*r^4 +
   4993871077*7*r^6 +
   1244634645*9*r^8 +
   310925994*11*r^10 +
   77717134*13*r^12 +
   19428390*15*r^14 +
   4857041*17*r^16 +
   1214256*19*r^18 +
   303563*21*r^20 +
   75890*23*r^22) / 10^12

def defect (r : ℝ) :=
  (2000000000000000000000000*r^0 +
   706905166299701009036640*r^2 +
   3203915246871668578495440*r^4 +
   4003967683362627571565190*r^6 +
   5355219294355992262875100*r^8 +
   100368237423887140160370*r^10 +
   4005694873793775316336280*r^12 +
   8683153770265515923231290*r^14 +
   17062997287112727716103980*r^16 +
   19492152071063687023871790*r^18 +
   21856014684403394697837860*r^20 +
   22835263229662322691966900*r^22 +
   512262196313643888402551946440*r^24 +
   106343146459139975882239361840*r^26 +
   23823722853938496874216960500*r^28 +
   5342467216973198980628259340*r^30 +
   1186183496552725771089338280*r^32 +
   259416016852353895368266350*r^34 +
   55585407796774383742887080*r^36 +
   11580059027168269340154580*r^38 +
   2315994782487037455212440*r^40 +
   434247069675550549386710*r^42 +
   72374114251124763430600*r^44 +
   9046674875590665359000*r^46) / 10^36

set_option maxHeartbeats 800000 in
lemma reg_deriv (r : ℝ) : HasDerivAt reg (grad r) r := by
  unfold reg grad
  convert (((((((((((((((hasDerivAt_id' r).pow 1).const_mul 523598775596).add
      (((hasDerivAt_id' r).pow 3).const_mul 86128546333)).add
      (((hasDerivAt_id' r).pow 5).const_mul 20239397141)).add
      (((hasDerivAt_id' r).pow 7).const_mul 4993871077)).add
      (((hasDerivAt_id' r).pow 9).const_mul 1244634645)).add
      (((hasDerivAt_id' r).pow 11).const_mul 310925994)).add
      (((hasDerivAt_id' r).pow 13).const_mul 77717134)).add
      (((hasDerivAt_id' r).pow 15).const_mul 19428390)).add
      (((hasDerivAt_id' r).pow 17).const_mul 4857041)).add
      (((hasDerivAt_id' r).pow 19).const_mul 1214256)).add
      (((hasDerivAt_id' r).pow 21).const_mul 303563)).add
      (((hasDerivAt_id' r).pow 23).const_mul 75890))).div_const (10^12) using 1
  norm_num
  ring

set_option maxHeartbeats 1400000 in
lemma equation (hr : 0 < r) :
    residual reg grad r = (tau-1.57079632679)*(1+reg r^2)+defect r := by
  rw [residual]
  have h : 2*reg r/r = 1.57079632679*(1+reg r^2)-grad r-defect r := by
    rw [div_eq_iff hr.ne']
    unfold reg grad defect
    ring
  rw [h]
  ring

lemma tau_range : 1.57079632679 ≤ tau ∧ tau ≤ 1.5707963268 := by
  unfold tau
  constructor <;> linarith [Real.pi_gt_d20,Real.pi_lt_d20]

lemma reg_range (hr : r ∈ Ioo (0:ℝ) 1) : 0 ≤ reg r ∧ reg r ≤ 0.63661975 := by
  have hp := hr.1.le
  have he : reg r ≤ reg 1 := by
    unfold reg
    gcongr <;> exact hr.2.le
  exact ⟨by unfold reg; positivity,he.trans (by norm_num [reg])⟩

set_option maxHeartbeats 800000 in
lemma defect_range (hr : r ∈ Ioo (0:ℝ) 1) : 0 ≤ defect r ∧ defect r ≤ 0.00000065 := by
  have hp := hr.1.le
  have he : defect r ≤ defect 1 := by
    unfold defect
    gcongr <;> exact hr.2.le
  exact ⟨by unfold defect; positivity,he.trans (by norm_num [defect])⟩

theorem cot_error (hr : r ∈ Ioo (0:ℝ) 1) :
    |1/(tau*r)-cos (tau*r)/sin (tau*r)-reg r| ≤ 0.0000014 := by
  rw [show (0.0000014:ℝ)=2*0.0000007 by norm_num]
  apply gap_approx (by norm_num) reg_deriv _ _ hr
  · intro u hu
    exact (mul_le_mul tau_range.2 (reg_range hu).2 (reg_range hu).1 (by norm_num)).trans
      (by norm_num)
  · intro u hu
    rw [equation hu.1]
    have hh := sub_nonneg.mpr tau_range.1
    have hg := (defect_range hu).1
    rw [abs_of_nonneg (by positivity)]
    have he := mul_le_mul (show tau-1.57079632679 ≤ 0.00000000001 by linarith [tau_range.2])
      (show 1+reg u^2 ≤ 2 by nlinarith [(reg_range hu).1,(reg_range hu).2])
      (by positivity) (by norm_num)
    linarith only [he,(defect_range hu).2]

end Zolotarev.Seven.Direct
