module

public import Proof.BetaMean
public import BerryEsseen.Analysis.BinomialCentralAsymptotics

@[expose] public section

/-! Identification of the beta density with the polynomial
at an integer mean. -/
noncomputable section
namespace Zolotarev.Beta
open Set Real MeasureTheory Function BerryEsseen
namespace Bias
variable (b : Bias) {n k : ℕ}

lemma complement : 1-b.p = b.q := by linarith only [b.sum]

lemma mean_complement (hk : k < n) (hp : (n:ℝ)*b.p = k) :
    (n:ℝ)*b.q = ↑(n-k) := by
  rw [Nat.cast_sub hk.le,← b.complement]
  linarith

lemma ratio (hk : k < n) (hp : (n:ℝ)*b.p = k) {t : ℝ} (ht : t ∈ b.I) :
    b.density n t = ((b.p+t)/b.p)^k*((b.q-t)/b.q)^(n-1-k) := by
  have ha : 0 < b.p+t := by linarith [ht.1]
  have hb : 0 < b.q-t := sub_pos.mpr ht.2
  have hq := b.qpos
  have he : -((n:ℝ)*b.D t) =
      k*log ((b.p+t)/b.p) + (↑(n-k) : ℝ)*log ((b.q-t)/b.q) := by
    rw [← hp,← b.mean_complement hk hp,D]
    ring
  rw [density,he,exp_add,exp_nat_mul,exp_nat_mul,
    exp_log (div_pos ha b.pos),exp_log (div_pos hb hq),
    show n-k = (n-1-k)+1 by omega,pow_succ]
  field_simp

lemma density_integrable (hk : k < n) (hp : (n:ℝ)*b.p = k) :
    IntegrableOn (b.density n) b.I := by
  have hc : Continuous (fun t => ((b.p+t)/b.p)^k*((b.q-t)/b.q)^(n-1-k)) := by
    have := b.pos.ne'
    have := b.qpos.ne'
    fun_prop
  exact (hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
    (fun _ ht => (b.ratio hk hp ht).symm) measurableSet_Ioo

lemma step_choose (hk : k < n) (hp : (n:ℝ)*b.p = k) :
    ((n-1).choose k : ℝ) = (n.choose k : ℝ)*b.q := by
  have he := Nat.choose_mul_succ_eq (n-1) k
  rw [show n-1+1 = n by omega] at he
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply mul_right_cancel₀ hn.ne'
  rw [mul_assoc,mul_comm b.q,b.mean_complement hk hp]
  exact_mod_cast he

lemma weighted (hk : k < n) (hp : (n:ℝ)*b.p = k) {t : ℝ} (ht : t ∈ b.I) :
    bernoulliSumMass b.p n k * b.density n t =
      ((n-1).choose k : ℝ)*( (b.p+t)^k*(1-(b.p+t))^(n-1-k)) := by
  rw [b.ratio hk hp ht,b.step_choose hk hp,bernoulliSumMass,b.complement,
    show 1-(b.p+t) = b.q-t by linarith only [b.sum],
    show n-k = (n-1-k)+1 by omega,pow_succ,div_pow,div_pow]
  have := b.pos
  have := b.qpos
  field_simp

end Bias
end Zolotarev.Beta
