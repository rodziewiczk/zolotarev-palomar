module

public import Proof.UniformScalar
public import Proof.DriftEnd
public import Proof.DriftTestsA
public import Proof.DriftTestsB
public import Proof.DriftTestsC
public import Proof.DriftTestsD
public import Proof.DriftTestsE
public import Proof.DriftTestsF
public import Proof.DriftTestsG
public import Proof.DriftTestsH

@[expose] public section

/-! The lower comparison is unconditional across the entire remaining range. -/
noncomputable section
namespace Zolotarev.Uniform
open Real Set Bridge Central BerryEsseen Beta
variable {n : ℕ}

theorem target_le (hn : 19 ≤ n) : target n ≤ CQ n := by
  by_cases hm : 48 ≤ n
  · exact displaced_lower hm
  have he : 0.409733 - (0.0423:ℝ)/n < CQ n := by
    interval_cases n
    · exact direct19
    · exact direct20
    · exact direct21
    · exact direct22
    · exact direct23
    · exact direct24
    · exact direct25
    · exact direct26
    · exact direct27
    · exact direct28
    · exact direct29
    · exact direct30
    · exact direct31
    · exact direct32
    · exact direct33
    · exact direct34
    · exact direct35
    · exact direct36
    · exact direct37
    · exact direct38
    · exact direct39
    · exact direct40
    · exact direct41
    · exact direct42
    · exact direct43
    · exact direct44
    · exact direct45
    · exact direct46
    · exact direct47
  exact le_trans (sub_le_sub esseen_interval.2 le_rfl) he.le

theorem scalar_suffices (hn : 19 ≤ n) (h : Scalar n (target n)) :
    optimalConstant n = CQ n :=
  scalar_equality hn (target_floor hn) (target_le hn) h

end Zolotarev.Uniform
