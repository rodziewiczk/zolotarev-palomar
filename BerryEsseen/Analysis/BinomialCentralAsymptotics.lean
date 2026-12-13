module

public import BerryEsseen.Analysis.BinomialStirlingBounds
public import BerryEsseen.Analysis.GaussianTailBounds
public import BerryEsseen.Probability.BernoulliSum

/-!
# Central Binomial CDF Asymptotics via the Incomplete Beta Integral and Laplace's Method

For any `p ∈ (0, 1)` and `k_n = ⌊n p⌋`, this module proves the full-sequence
first-order lattice/skewness asymptotic (`Proposition j:external:limit`):
```text
√n * ((∑ j ∈ Finset.range (k_n + 1), bernoulliSumMass p n j) -
    gaussianCDF (bernoulliSumAtom p n k_n))
  → (2 - p) / (3 * √(2 * π * (p * (1 - p))))
```
as `n → ∞`.

## Mathematical proof outline

1. **Exact incomplete-Beta identity (`sum_bernoulliSumMass_eq_beta_integral`):**
   Differentiating `t ↦ ∑_{j ≤ k} C(n, j) t^j (1 - t)^(n - j)` term-by-term
   telescopes to `-n * C(n - 1, k) * t^k * (1 - t)^(n - 1 - k)`. For `k < n` the sum
   vanishes at `t = 1`, so the Fundamental Theorem of Calculus yields
   `∑_{j ≤ k} bernoulliSumMass p n j = n * C(n - 1, k) * ∫_{p..1} t^k (1 - t)^(n - 1 - k) dt`.
2. **Laplace rescaling (`sum_bernoulliSumMass_eq_prefactor_mul_laplace`):**
   Substituting `t = p + (√(p(1 - p)) / √n) u` factors the binomial CDF into
   `binomialBetaPrefactor p n k * binomialLaplaceIntegral p n k`, where
   `√n * (binomialBetaPrefactor p n k_n - 1) → 0` was proved in
   `BinomialStirlingBounds.lean` from Robbins' Stirling bounds.
3. **Splitting at `M_n = n^(1/16)` (`fourthSqrt n`):**
   Writing `s = fourthSqrt n` avoids fractional real powers (`s^8 = √n`, `s^16 = n`).
   - On `[s, U_n]`, `1 + x ≤ exp x` and `1 - y ≤ exp(-y - y^2 / 2)` give uniform
     Gaussian decay `≤ exp(u / (1 - p) - (p / 4) u^2)`, making the `√n`-scaled tail
     `O(s^8 exp(-(p/8) s^2)) = O(s^(-2)) → 0`.
   - On `[0, s]`, the quartic bound for `log(1 + z)` and quadratic bound for `exp y`
     approximate the integrand by `exp(-u^2 / 2) (1 + w_n(u))` with uniform pointwise
     error `O(s^6 / n)`, whose `√n`-scaled integral over `[0, s]` is `O(s^(-1)) → 0`.
   - Integrating `exp(-u^2 / 2) (1 + w_n(u))` explicitly on `[0, s]` by FTC cancels
     the fractional-part oscillation `θ_n = n p - ⌊n p⌋` against the linear Taylor term
     of `Φ(x_n)`, leaving `(2 - p) / (3 √(2 π p (1 - p)))`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators

namespace BerryEsseen

/-! ## 1. Exact incomplete-Beta integral representation of the binomial CDF -/

private theorem choose_mul_succ_eq_pred {n k : ℕ} (hk : k + 1 < n) :
    n.choose (k + 1) * (k + 1) = n * (n - 1).choose k := by
  rcases n with _ | m
  · omega
  · simp only [Nat.succ_sub_succ_eq_sub]
    have hkm : k ≤ m := by omega
    have hpos : 0 < k.factorial * (m - k).factorial :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    apply Nat.mul_right_cancel hpos
    have lhs_eq :
        (m + 1).choose (k + 1) * (k + 1) * (k.factorial * (m - k).factorial) =
          (m + 1).factorial := by
      calc
        (m + 1).choose (k + 1) * (k + 1) * (k.factorial * (m - k).factorial) =
            (m + 1).choose (k + 1) * ((k + 1) * k.factorial) * (m - k).factorial := by ring
        _ = (m + 1).choose (k + 1) * (k + 1).factorial * (m - k).factorial := by
          rw [← Nat.factorial_succ]
        _ = (m + 1).factorial := by
          have hc := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ m + 1 by omega)
          simpa only [Nat.succ_sub_succ_eq_sub] using hc
    have rhs_eq :
        (m + 1) * m.choose k * (k.factorial * (m - k).factorial) = (m + 1).factorial := by
      calc
        (m + 1) * m.choose k * (k.factorial * (m - k).factorial) =
            (m + 1) * (m.choose k * k.factorial * (m - k).factorial) := by ring
        _ = (m + 1) * m.factorial := by rw [Nat.choose_mul_factorial_mul_factorial hkm]
        _ = (m + 1).factorial := (Nat.factorial_succ m).symm
    exact lhs_eq.trans rhs_eq.symm

private theorem choose_mul_sub_eq_pred {n k : ℕ} (hk : k + 1 < n) :
    n.choose (k + 1) * (n - (k + 1)) = n * (n - 1).choose (k + 1) := by
  rcases n with _ | m
  · omega
  · simp only [Nat.succ_sub_succ_eq_sub]
    have hkm : k + 1 ≤ m := by omega
    have hsub_succ : m - k = (m - (k + 1)) + 1 := by omega
    have hpos : 0 < (k + 1).factorial * (m - (k + 1)).factorial :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    apply Nat.mul_right_cancel hpos
    have lhs_eq :
        (m + 1).choose (k + 1) * (m - k) *
            ((k + 1).factorial * (m - (k + 1)).factorial) =
          (m + 1).factorial := by
      calc
        (m + 1).choose (k + 1) * (m - k) *
            ((k + 1).factorial * (m - (k + 1)).factorial) =
          (m + 1).choose (k + 1) * (k + 1).factorial *
            ((m - k) * (m - (k + 1)).factorial) := by ring
        _ = (m + 1).choose (k + 1) * (k + 1).factorial * (m - k).factorial := by
          rw [hsub_succ, ← Nat.factorial_succ]
        _ = (m + 1).factorial := by
          have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_succ_of_le hkm)
          simpa only [Nat.succ_sub_succ_eq_sub] using hc
    have rhs_eq :
        (m + 1) * m.choose (k + 1) *
            ((k + 1).factorial * (m - (k + 1)).factorial) =
          (m + 1).factorial := by
      calc
        (m + 1) * m.choose (k + 1) *
            ((k + 1).factorial * (m - (k + 1)).factorial) =
          (m + 1) * (m.choose (k + 1) * (k + 1).factorial * (m - (k + 1)).factorial) := by ring
        _ = (m + 1) * m.factorial := by
          rw [Nat.choose_mul_factorial_mul_factorial hkm]
        _ = (m + 1).factorial := (Nat.factorial_succ m).symm
    exact lhs_eq.trans rhs_eq.symm

/-- Term-by-term differentiation of the binomial CDF with respect to `p` telescopes to
`-n * C(n - 1, k) * p^k * (1 - p)^(n - 1 - k)` whenever `k < n`. -/
theorem hasDerivAt_sum_bernoulliSumMass {n : ℕ} :
    ∀ {k : ℕ}, k < n → ∀ t : ℝ,
      HasDerivAt
        (fun s : ℝ => ∑ j ∈ Finset.range (k + 1), bernoulliSumMass s n j)
        (-((n : ℝ) * ((n - 1).choose k : ℝ) * t ^ k * (1 - t) ^ (n - 1 - k))) t
  | 0, hk, t => by
    have hn1 : (n - 1) + 1 = n := by omega
    have hfn :
        (fun s : ℝ => ∑ j ∈ Finset.range 1, bernoulliSumMass s n j) =
          fun s : ℝ => (1 - s) ^ ((n - 1) + 1) := by
      funext s
      simp [bernoulliSumMass, hn1]
    rw [hfn]
    have hd_sub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    refine (hd_sub.pow ((n - 1) + 1)).congr_deriv ?_
    rw [hn1]
    simp
  | k + 1, hk, t => by
    have hk0 : k < n := by omega
    have ih := hasDerivAt_sum_bernoulliSumMass hk0 t
    have hsub : n - (k + 1) = (n - 1 - (k + 1)) + 1 := by omega
    have hsub_prev : n - 1 - k = (n - 1 - (k + 1)) + 1 := by omega
    have hfn :
        (fun s : ℝ => ∑ j ∈ Finset.range (k + 2), bernoulliSumMass s n j) =
          fun s : ℝ =>
            (∑ j ∈ Finset.range (k + 1), bernoulliSumMass s n j) +
              (n.choose (k + 1) : ℝ) *
                (s ^ (k + 1) * (1 - s) ^ ((n - 1 - (k + 1)) + 1)) := by
      funext s
      rw [Finset.sum_range_succ]
      unfold bernoulliSumMass
      rw [hsub]
      ring
    rw [hfn]
    have hd1 : HasDerivAt (fun s : ℝ => s ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * t ^ k) t := by
      simpa using hasDerivAt_pow (k + 1) t
    have hd_one_sub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have hd2 :
        HasDerivAt (fun s : ℝ => (1 - s) ^ ((n - 1 - (k + 1)) + 1))
          ((((n - 1 - (k + 1)) + 1 : ℕ) : ℝ) * (1 - t) ^ (n - 1 - (k + 1)) * (-1)) t := by
      convert hd_one_sub.pow ((n - 1 - (k + 1)) + 1) using 1
      simp
    have hd_term := (hd1.mul hd2).const_mul (n.choose (k + 1) : ℝ)
    refine (ih.add hd_term).congr_deriv ?_
    have hc1 : (n.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        (n : ℝ) * ((n - 1).choose k : ℝ) := by
      exact_mod_cast choose_mul_succ_eq_pred hk
    have hc2 : (n.choose (k + 1) : ℝ) * (((n - 1 - (k + 1)) + 1 : ℕ) : ℝ) =
        (n : ℝ) * ((n - 1).choose (k + 1) : ℝ) := by
      rw [← hsub]
      exact_mod_cast choose_mul_sub_eq_pred hk
    rw [hsub_prev]
    linear_combination
      t ^ k * (1 - t) ^ ((n - 1 - (k + 1)) + 1) * hc1 -
        t ^ (k + 1) * (1 - t) ^ (n - 1 - (k + 1)) * hc2

private theorem sum_bernoulliSumMass_at_one {n k : ℕ} (hk : k < n) :
    (∑ j ∈ Finset.range (k + 1), bernoulliSumMass 1 n j) = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  have hjn : n - j ≠ 0 := by
    have hj_lt : j < k + 1 := Finset.mem_range.mp hj
    omega
  unfold bernoulliSumMass
  simp [zero_pow hjn]

/-- Exact incomplete-Beta representation of the binomial CDF for all `k < n` and all `p : ℝ`. -/
theorem sum_bernoulliSumMass_eq_beta_integral {n k : ℕ} (hk : k < n) (p : ℝ) :
    (∑ j ∈ Finset.range (k + 1), bernoulliSumMass p n j) =
      (n : ℝ) * ((n - 1).choose k : ℝ) * ∫ t in p..1, t ^ k * (1 - t) ^ (n - 1 - k) := by
  let F : ℝ → ℝ := fun s => -(∑ j ∈ Finset.range (k + 1), bernoulliSumMass s n j)
  have hderiv : ∀ t : ℝ,
      HasDerivAt F ((n : ℝ) * ((n - 1).choose k : ℝ) * (t ^ k * (1 - t) ^ (n - 1 - k))) t := by
    intro t
    refine (hasDerivAt_sum_bernoulliSumMass hk t).neg.congr_deriv ?_
    ring
  have hint : IntervalIntegrable
      (fun t : ℝ => (n : ℝ) * ((n - 1).choose k : ℝ) * (t ^ k * (1 - t) ^ (n - 1 - k)))
      volume p 1 :=
    Continuous.intervalIntegrable (by fun_prop) p 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) hint
  rw [intervalIntegral.integral_const_mul] at hftc
  have hF1 : F 1 = 0 := by simp [F, sum_bernoulliSumMass_at_one hk]
  dsimp [F] at hftc hF1
  linarith

/-! ## 2. Laplace rescaling around `t = p` -/

/-- Rescaled Beta integrand after `t = p + (√(p(1-p)) / √n) u`. -/
def binomialLaplaceIntegrand (p : ℝ) (n k : ℕ) (u : ℝ) : ℝ :=
  (1 + Real.sqrt (p * (1 - p)) * u / (p * Real.sqrt (n : ℝ))) ^ k *
    (1 - Real.sqrt (p * (1 - p)) * u / ((1 - p) * Real.sqrt (n : ℝ))) ^ (n - 1 - k)

/-- Upper integration limit `(1 - p) √n / √(p(1-p))` corresponding to `t = 1`. -/
def binomialLaplaceUpper (p : ℝ) (n : ℕ) : ℝ :=
  (1 - p) * Real.sqrt (n : ℝ) / Real.sqrt (p * (1 - p))

/-- Rescaled Laplace integral `(1 / √(2π)) ∫_{0..U_n} binomialLaplaceIntegrand p n k u du`. -/
def binomialLaplaceIntegral (p : ℝ) (n k : ℕ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) *
    ∫ u in (0 : ℝ)..binomialLaplaceUpper p n, binomialLaplaceIntegrand p n k u

/-- Exact factorization `∑_{j ≤ k} bernoulliSumMass p n j = binomialBetaPrefactor * binomialLaplaceIntegral`
for every `p ∈ (0, 1)` and `k < n`. -/
theorem sum_bernoulliSumMass_eq_prefactor_mul_laplace
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {n k : ℕ} (hk : k < n) :
    (∑ j ∈ Finset.range (k + 1), bernoulliSumMass p n j) =
      binomialBetaPrefactor p n k * binomialLaplaceIntegral p n k := by
  have hn_pos : 0 < n := by omega
  have hp_pos : 0 < p := hp.1
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp.2
  have hσ_pos : 0 < Real.sqrt (p * (1 - p)) := sqrt_mul_one_sub_pos_of_mem_Ioo hp
  have hn_sqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
  set c : ℝ := Real.sqrt (p * (1 - p)) / Real.sqrt (n : ℝ)
  have hc_pos : 0 < c := div_pos hσ_pos hn_sqrt_pos
  rw [sum_bernoulliSumMass_eq_beta_integral hk p]
  have hcomp :=
    intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := binomialLaplaceUpper p n)
      (c := c) (fun t : ℝ => t ^ k * (1 - t) ^ (n - 1 - k)) hc_pos.ne' p
  have ha_eq : c * 0 + p = p := by ring
  have hb_eq : c * binomialLaplaceUpper p n + p = 1 := by
    dsimp [c, binomialLaplaceUpper]
    field_simp [hσ_pos.ne', hn_sqrt_pos.ne']
    ring
  rw [ha_eq, hb_eq, smul_eq_mul] at hcomp
  have hint_eq :
      (∫ u in (0 : ℝ)..binomialLaplaceUpper p n,
          (c * u + p) ^ k * (1 - (c * u + p)) ^ (n - 1 - k)) =
        p ^ k * (1 - p) ^ (n - 1 - k) *
          ∫ u in (0 : ℝ)..binomialLaplaceUpper p n, binomialLaplaceIntegrand p n k u := by
    have hfun :
        (fun u : ℝ => (c * u + p) ^ k * (1 - (c * u + p)) ^ (n - 1 - k)) =
          fun u : ℝ =>
            p ^ k * (1 - p) ^ (n - 1 - k) * binomialLaplaceIntegrand p n k u := by
      funext u
      unfold binomialLaplaceIntegrand
      have h1 : c * u + p = p * (1 + Real.sqrt (p * (1 - p)) * u / (p * Real.sqrt (n : ℝ))) := by
        dsimp [c]
        field_simp [hp_pos.ne', hn_sqrt_pos.ne']
        ring
      have h2 :
          1 - (c * u + p) =
            (1 - p) * (1 - Real.sqrt (p * (1 - p)) * u / ((1 - p) * Real.sqrt (n : ℝ))) := by
        dsimp [c]
        field_simp [hq_pos.ne', hn_sqrt_pos.ne']
        ring
      rw [h2, h1, mul_pow, mul_pow]
      ring
    rw [hfun, intervalIntegral.integral_const_mul]
  have hbeta_int :
      (∫ t in p..1, t ^ k * (1 - t) ^ (n - 1 - k)) =
        c * (p ^ k * (1 - p) ^ (n - 1 - k) *
          ∫ u in (0 : ℝ)..binomialLaplaceUpper p n, binomialLaplaceIntegrand p n k u) := by
    rw [← hint_eq, hcomp]
    field_simp [hc_pos.ne']
  rw [hbeta_int]
  unfold binomialBetaPrefactor binomialLaplaceIntegral
  have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  dsimp [c]
  field_simp [h2pi_pos.ne', hn_sqrt_pos.ne']

/-! ## 3. Iterated square-root cutoff `fourthSqrt n = n^(1/16)` and tail decay -/

/-- Moderate-deviation cutoff `n^(1/16)` expressed via four nested square roots so
that `fourthSqrt n ^ 8 = √n` and `fourthSqrt n ^ 16 = n` hold by elementary algebra. -/
def fourthSqrt (n : ℕ) : ℝ :=
  Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ))))

theorem fourthSqrt_nonneg (n : ℕ) : 0 ≤ fourthSqrt n := by
  unfold fourthSqrt
  positivity

theorem fourthSqrt_pos {n : ℕ} (hn : 0 < n) : 0 < fourthSqrt n := by
  unfold fourthSqrt
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  positivity

theorem fourthSqrt_sq (n : ℕ) :
    fourthSqrt n ^ 2 = Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ))) := by
  unfold fourthSqrt
  exact Real.sq_sqrt (by positivity)

theorem fourthSqrt_pow_eight (n : ℕ) : fourthSqrt n ^ 8 = Real.sqrt (n : ℝ) := by
  have h4 : fourthSqrt n ^ 4 = Real.sqrt (Real.sqrt (n : ℝ)) := by
    calc
      fourthSqrt n ^ 4 = (fourthSqrt n ^ 2) ^ 2 := by ring
      _ = Real.sqrt (Real.sqrt (n : ℝ)) := by rw [fourthSqrt_sq, Real.sq_sqrt (by positivity)]
  calc
    fourthSqrt n ^ 8 = (fourthSqrt n ^ 4) ^ 2 := by ring
    _ = Real.sqrt (n : ℝ) := by rw [h4, Real.sq_sqrt (by positivity)]

theorem fourthSqrt_pow_sixteen (n : ℕ) : fourthSqrt n ^ 16 = (n : ℝ) := by
  calc
    fourthSqrt n ^ 16 = (fourthSqrt n ^ 8) ^ 2 := by ring
    _ = (n : ℝ) := by rw [fourthSqrt_pow_eight, Real.sq_sqrt (Nat.cast_nonneg n)]

theorem tendsto_fourthSqrt_atTop : Tendsto fourthSqrt atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  rcases le_or_gt B 0 with hB | hB
  · exact Eventually.of_forall fun n => hB.trans (fourthSqrt_nonneg n)
  · filter_upwards [eventually_ge_atTop (Nat.ceil (B ^ 16))] with n hn
    have hpow : B ^ 16 ≤ fourthSqrt n ^ 16 := by
      rw [fourthSqrt_pow_sixteen]
      exact (Nat.le_ceil _).trans (by exact_mod_cast hn)
    by_contra hlt
    have hlt' : fourthSqrt n < B := lt_of_not_ge hlt
    have hstrict : fourthSqrt n ^ 16 < B ^ 16 :=
      pow_lt_pow_left₀ hlt' (fourthSqrt_nonneg n) (by norm_num)
    linarith

private theorem tendsto_inv_fourthSqrt_zero :
    Tendsto (fun n : ℕ => 1 / fourthSqrt n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_fourthSqrt_atTop

private theorem tendsto_pow_eight_mul_exp_neg_sq_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => fourthSqrt n ^ 8 * Real.exp (-c * fourthSqrt n ^ 2)) atTop (𝓝 0) := by
  have hzero :
      Tendsto (fun n : ℕ => 120 / c ^ 5 * (1 / fourthSqrt n * (1 / fourthSqrt n)))
        atTop (𝓝 0) := by
    have h := (tendsto_inv_fourthSqrt_zero.mul tendsto_inv_fourthSqrt_zero).const_mul (120 / c ^ 5)
    rwa [mul_zero, mul_zero] at h
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [tendsto_fourthSqrt_atTop.eventually_ge_atTop 1] with n hs1
  set s : ℝ := fourthSqrt n
  have hs_pos : 0 < s := by linarith
  have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ c * s ^ 2 by positivity) 6
  have hterm : (c * s ^ 2) ^ 5 / 120 ≤ Real.exp (c * s ^ 2) := by
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith [show 0 ≤ c * s ^ 2 by positivity,
      show 0 ≤ (c * s ^ 2) ^ 2 by positivity,
      show 0 ≤ (c * s ^ 2) ^ 3 by positivity,
      show 0 ≤ (c * s ^ 2) ^ 4 by positivity]
  have hexp_inv : Real.exp (-c * s ^ 2) ≤ 120 / (c ^ 5 * s ^ 10) := by
    have hrew : -c * s ^ 2 = -(c * s ^ 2) := by ring
    have hprod := mul_le_mul_of_nonneg_left hterm (show 0 ≤ Real.exp (-(c * s ^ 2)) by positivity)
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hprod
    have hpow : (c * s ^ 2) ^ 5 / 120 = c ^ 5 * s ^ 10 / 120 := by ring
    rw [hpow] at hprod
    rw [hrew, le_div_iff₀ (by positivity)]
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    s ^ 8 * Real.exp (-c * s ^ 2) ≤ s ^ 8 * (120 / (c ^ 5 * s ^ 10)) :=
      mul_le_mul_of_nonneg_left hexp_inv (by positivity)
    _ = 120 / c ^ 5 * (1 / s * (1 / s)) := by
      field_simp [hc.ne', hs_pos.ne']

/-- Uniform Gaussian-decay majorant on `[0, binomialLaplaceUpper p n]` when `2 ≤ n (1 - p)`
and `1 ≤ n`. -/
theorem binomialLaplaceIntegrand_bounds_on_Icc
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n)
    (hnq : 2 ≤ (n : ℝ) * (1 - p)) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) (binomialLaplaceUpper p n)) :
    0 ≤ binomialLaplaceIntegrand p n (Nat.floor ((n : ℝ) * p)) u ∧
      binomialLaplaceIntegrand p n (Nat.floor ((n : ℝ) * p)) u ≤
        Real.exp (u / (1 - p) - p / 4 * u ^ 2) := by
  set k : ℕ := Nat.floor ((n : ℝ) * p)
  set m : ℕ := n - 1 - k
  have hp_pos : 0 < p := hp.1
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp.2
  have hn_pos : 0 < n := by omega
  have hnR_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_sqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR_pos
  have hσ_pos : 0 < Real.sqrt (p * (1 - p)) := sqrt_mul_one_sub_pos_of_mem_Ioo hp
  set x : ℝ := Real.sqrt (p * (1 - p)) * u / (p * Real.sqrt (n : ℝ))
  set y : ℝ := Real.sqrt (p * (1 - p)) * u / ((1 - p) * Real.sqrt (n : ℝ))
  have hx_nn : 0 ≤ x := by dsimp [x]; exact div_nonneg (mul_nonneg hσ_pos.le hu.1) (by positivity)
  have hy_nn : 0 ≤ y := by dsimp [y]; exact div_nonneg (mul_nonneg hσ_pos.le hu.1) (by positivity)
  have hy_le_one : y ≤ 1 := by
    dsimp [y]
    rw [div_le_one (by positivity)]
    have hu_hi := hu.2
    unfold binomialLaplaceUpper at hu_hi
    rw [le_div_iff₀ hσ_pos] at hu_hi
    linarith
  constructor
  · unfold binomialLaplaceIntegrand
    exact mul_nonneg (pow_nonneg (by linarith) k) (pow_nonneg (by linarith) m)
  · have h1 : (1 + x) ^ k ≤ Real.exp ((k : ℝ) * x) := by
      calc
        (1 + x) ^ k ≤ Real.exp x ^ k :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) k
        _ = Real.exp ((k : ℝ) * x) := (Real.exp_nat_mul x k).symm
    have h2 : (1 - y) ^ m ≤ Real.exp (-(m : ℝ) * y - (m : ℝ) * y ^ 2 / 2) := by
      calc
        (1 - y) ^ m ≤ Real.exp (-y - y ^ 2 / 2) ^ m :=
          pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg_sub_sq hy_nn) m
        _ = Real.exp ((m : ℝ) * (-y - y ^ 2 / 2)) := (Real.exp_nat_mul _ m).symm
        _ = Real.exp (-(m : ℝ) * y - (m : ℝ) * y ^ 2 / 2) := by congr 1; ring
    unfold binomialLaplaceIntegrand
    change (1 + x) ^ k * (1 - y) ^ m ≤ _
    have hprod := mul_le_mul h1 h2 (pow_nonneg (by linarith) m) (Real.exp_pos _).le
    rw [← Real.exp_add] at hprod
    refine hprod.trans (Real.exp_le_exp.mpr ?_)
    have hk_le_np : (k : ℝ) ≤ (n : ℝ) * p := Nat.floor_le (by positivity)
    have hk_lt_n : k < n := by
      have hlt : (k : ℝ) < (n : ℝ) := by nlinarith [hp.2]
      exact Nat.cast_lt.mp hlt
    have hmR : (m : ℝ) = (n : ℝ) - 1 - (k : ℝ) := by
      dsimp [m]
      rw [Nat.cast_sub (by omega : k ≤ n - 1), Nat.cast_sub hn, Nat.cast_one]
    have hm_ge : (n : ℝ) * (1 - p) - 1 ≤ (m : ℝ) := by linarith
    have hm_half : (n : ℝ) * (1 - p) / 2 ≤ (m : ℝ) := by linarith
    have hσ_le_one : Real.sqrt (p * (1 - p)) ≤ 1 := by
      rw [Real.sqrt_le_one]
      nlinarith [hp_pos, hq_pos]
    have hsqrt_ge_one : 1 ≤ Real.sqrt (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      simpa using Real.sqrt_le_sqrt hn1
    have hlin :
        (k : ℝ) * x - (m : ℝ) * y ≤ u / (1 - p) := by
      have hkx : (k : ℝ) * x ≤ ((n : ℝ) * p) * x :=
        mul_le_mul_of_nonneg_right hk_le_np hx_nn
      have hmy : ((n : ℝ) * (1 - p) - 1) * y ≤ (m : ℝ) * y :=
        mul_le_mul_of_nonneg_right hm_ge hy_nn
      have hdiff_eq :
          ((n : ℝ) * p) * x - ((n : ℝ) * (1 - p) - 1) * y = y := by
        dsimp [x, y]
        field_simp [hp_pos.ne', hq_pos.ne', hn_sqrt_pos.ne']
        ring
      have hy_le : y ≤ u / (1 - p) := by
        dsimp [y]
        rw [div_le_div_iff₀ (by positivity) hq_pos]
        have h1' : Real.sqrt (p * (1 - p)) * u ≤ 1 * u :=
          mul_le_mul_of_nonneg_right hσ_le_one hu.1
        have h2' : u * 1 ≤ u * Real.sqrt (n : ℝ) :=
          mul_le_mul_of_nonneg_left hsqrt_ge_one hu.1
        nlinarith [hq_pos, h1', h2']
      linarith
    have hquad :
        p / 4 * u ^ 2 ≤ (m : ℝ) * y ^ 2 / 2 := by
      have hy2 : y ^ 2 = p * u ^ 2 / ((1 - p) * (n : ℝ)) := by
        dsimp [y]
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_pos hp_pos hq_pos).le,
          Real.sq_sqrt hnR_pos.le]
        field_simp [hq_pos.ne', hnR_pos.ne']
      calc
        p / 4 * u ^ 2 = ((n : ℝ) * (1 - p) / 2) * (p * u ^ 2 / ((1 - p) * (n : ℝ))) / 2 := by
          field_simp [hq_pos.ne', hnR_pos.ne']
          ring
        _ = ((n : ℝ) * (1 - p) / 2) * y ^ 2 / 2 := by rw [hy2]
        _ ≤ (m : ℝ) * y ^ 2 / 2 := by
          have := mul_le_mul_of_nonneg_right hm_half (sq_nonneg y)
          linarith
    linarith

/-- The `√n`-scaled Laplace tail on `fourthSqrt n .. binomialLaplaceUpper p n` vanishes as `n → ∞`. -/
theorem tendsto_sqrt_mul_binomialLaplaceTail_zero
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto
      (fun n : ℕ =>
        Real.sqrt (n : ℝ) *
          ((1 / Real.sqrt (2 * Real.pi)) *
            ∫ u in fourthSqrt n..binomialLaplaceUpper p n,
              binomialLaplaceIntegrand p n (Nat.floor ((n : ℝ) * p)) u))
      atTop (𝓝 0) := by
  have hp_pos : 0 < p := hp.1
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp.2
  have hσ_pos : 0 < Real.sqrt (p * (1 - p)) := sqrt_mul_one_sub_pos_of_mem_Ioo hp
  have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  set S₀ : ℝ := max 1 (max (8 / (p * (1 - p))) (Real.sqrt (p * (1 - p)) / (1 - p)))
  have hdecay := tendsto_pow_eight_mul_exp_neg_sq_zero (show 0 < p / 8 by positivity)
  have hzero :
      Tendsto
        (fun n : ℕ =>
          4 / p / Real.sqrt (2 * Real.pi) *
            (fourthSqrt n ^ 8 * Real.exp (-(p / 8) * fourthSqrt n ^ 2)))
        atTop (𝓝 0) := by
    have h := hdecay.const_mul (4 / p / Real.sqrt (2 * Real.pi))
    rwa [mul_zero] at h
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [tendsto_fourthSqrt_atTop.eventually_ge_atTop S₀,
    eventually_ge_atTop (Nat.ceil (2 / (1 - p)) + 1)] with n hsS₀ hn_ceil
  have hn1 : 1 ≤ n := by omega
  have hnq : 2 ≤ (n : ℝ) * (1 - p) := by
    have hc : (Nat.ceil (2 / (1 - p)) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.le_of_succ_le hn_ceil
    have hd : 2 / (1 - p) ≤ (n : ℝ) := (Nat.le_ceil _).trans hc
    rwa [div_le_iff₀ hq_pos] at hd
  set s : ℝ := fourthSqrt n
  have hs1 : 1 ≤ s := (le_max_left _ _).trans hsS₀
  have hs_8pq : 8 / (p * (1 - p)) ≤ s :=
    (le_trans (le_max_left _ _) (le_max_right _ _)).trans hsS₀
  have hs_upper_aux : Real.sqrt (p * (1 - p)) / (1 - p) ≤ s :=
    (le_trans (le_max_right _ _) (le_max_right _ _)).trans hsS₀
  have hs_le_U : s ≤ binomialLaplaceUpper p n := by
    unfold binomialLaplaceUpper
    rw [← fourthSqrt_pow_eight]
    change s ≤ (1 - p) * s ^ 8 / Real.sqrt (p * (1 - p))
    rw [le_div_iff₀ hσ_pos]
    rw [div_le_iff₀ hq_pos] at hs_upper_aux
    have hs7 : s ≤ s ^ 7 := le_self_pow₀ hs1 (by norm_num)
    have hs8 : s * s ≤ s ^ 8 := by
      calc
        s * s ≤ s * s ^ 7 := mul_le_mul_of_nonneg_left hs7 (by linarith)
        _ = s ^ 8 := by ring
    nlinarith [mul_le_mul_of_nonneg_left hs_upper_aux (show 0 ≤ s by linarith), hs8]
  have hint_f : IntervalIntegrable
      (binomialLaplaceIntegrand p n (Nat.floor ((n : ℝ) * p)))
      volume s (binomialLaplaceUpper p n) := by
    unfold binomialLaplaceIntegrand
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hint_maj : IntervalIntegrable
      (fun u : ℝ => u * Real.exp (-(p / 8) * u ^ 2))
      volume s (binomialLaplaceUpper p n) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h_nonneg :
      0 ≤ ∫ u in s..binomialLaplaceUpper p n,
        binomialLaplaceIntegrand p n (Nat.floor ((n : ℝ) * p)) u := by
    refine intervalIntegral.integral_nonneg hs_le_U fun u hu => ?_
    exact (binomialLaplaceIntegrand_bounds_on_Icc hp hn1 hnq ⟨by linarith [hu.1], hu.2⟩).1
  have h_le_maj :
      (∫ u in s..binomialLaplaceUpper p n,
          binomialLaplaceIntegrand p n (Nat.floor ((n : ℝ) * p)) u) ≤
        ∫ u in s..binomialLaplaceUpper p n, u * Real.exp (-(p / 8) * u ^ 2) := by
    refine intervalIntegral.integral_mono_on hs_le_U hint_f hint_maj fun u hu => ?_
    have hb := (binomialLaplaceIntegrand_bounds_on_Icc hp hn1 hnq ⟨by linarith [hu.1], hu.2⟩).2
    have hu_ge_s : s ≤ u := hu.1
    have hu_pos : 0 < u := by linarith
    have hlin_quad : u / (1 - p) ≤ p / 8 * u ^ 2 := by
      rw [div_le_iff₀ (mul_pos hp_pos hq_pos)] at hs_8pq
      have hsu : 8 ≤ u * (p * (1 - p)) :=
        hs_8pq.trans (mul_le_mul_of_nonneg_right hu_ge_s (by positivity))
      rw [div_le_iff₀ hq_pos]
      nlinarith
    have hexp_le : Real.exp (u / (1 - p) - p / 4 * u ^ 2) ≤ Real.exp (-(p / 8) * u ^ 2) :=
      Real.exp_le_exp.mpr (by linarith)
    calc
      binomialLaplaceIntegrand p n (Nat.floor ((n : ℝ) * p)) u ≤
          Real.exp (-(p / 8) * u ^ 2) := hb.trans hexp_le
      _ ≤ u * Real.exp (-(p / 8) * u ^ 2) :=
        le_mul_of_one_le_left (Real.exp_pos _).le (by linarith)
  have hftc_maj :
      (∫ u in s..binomialLaplaceUpper p n, u * Real.exp (-(p / 8) * u ^ 2)) =
        4 / p * (Real.exp (-(p / 8) * s ^ 2) -
          Real.exp (-(p / 8) * binomialLaplaceUpper p n ^ 2)) := by
    let G : ℝ → ℝ := fun t => -(4 / p) * Real.exp (-(p / 8) * t ^ 2)
    have hG_deriv : ∀ t : ℝ, HasDerivAt G (t * Real.exp (-(p / 8) * t ^ 2)) t := by
      intro t
      have hq : HasDerivAt (fun v : ℝ => -(p / 8) * v ^ 2) (-(p / 8) * (2 * t)) t := by
        simpa using (hasDerivAt_pow 2 t).const_mul (-(p / 8))
      refine (hq.exp.const_mul (-(4 / p))).congr_deriv ?_
      field_simp [hp_pos.ne']
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG_deriv t) hint_maj]
    dsimp [G]
    ring
  have h_int_bound :
      (∫ u in s..binomialLaplaceUpper p n,
          binomialLaplaceIntegrand p n (Nat.floor ((n : ℝ) * p)) u) ≤
        4 / p * Real.exp (-(p / 8) * s ^ 2) := by
    have hexpU_nn : 0 ≤ 4 / p * Real.exp (-(p / 8) * binomialLaplaceUpper p n ^ 2) := by
      positivity
    linarith [h_le_maj, hftc_maj]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (by positivity) h_nonneg)), ← fourthSqrt_pow_eight]
  have hrew_neg : -(p / 8) * s ^ 2 = -(p / 8 * s ^ 2) := by ring
  calc
    s ^ 8 * (1 / Real.sqrt (2 * Real.pi) *
        ∫ u in s..binomialLaplaceUpper p n,
          binomialLaplaceIntegrand p n (Nat.floor ((n : ℝ) * p)) u) ≤
      s ^ 8 * (1 / Real.sqrt (2 * Real.pi) * (4 / p * Real.exp (-(p / 8) * s ^ 2))) := by
      gcongr
    _ = 4 / p / Real.sqrt (2 * Real.pi) * (s ^ 8 * Real.exp (-(p / 8) * s ^ 2)) := by ring

/-! ## 4. Central Laplace expansion on `[0, fourthSqrt n]` -/

/-- First-order Edgeworth-Laplace correction inside the rescaled Beta integral. -/
def binomialLaplaceLinearTerm (p : ℝ) (n k : ℕ) (u : ℝ) : ℝ :=
  1 / Real.sqrt ((n : ℝ) * (p * (1 - p))) *
    ((p - ((n : ℝ) * p - (k : ℝ))) * u + (1 - 2 * p) / 3 * u ^ 3)

/-- First-order Gaussian-cubic comparison model on `[0, fourthSqrt n]`. -/
def binomialLaplaceModel (p : ℝ) (n k : ℕ) (u : ℝ) : ℝ :=
  Real.exp (-u ^ 2 / 2) * (1 + binomialLaplaceLinearTerm p n k u)

private theorem abs_intervalIntegral_le_of_abs_le_const
    {f : ℝ → ℝ} {b B : ℝ} (hb : 0 ≤ b)
    (hf : Continuous f) (hbound : ∀ u ∈ Set.Icc (0 : ℝ) b, |f u| ≤ B) :
    |∫ u in (0 : ℝ)..b, f u| ≤ B * b := by
  have hint_f : IntervalIntegrable f volume 0 b := hf.intervalIntegrable 0 b
  have hint_c : IntervalIntegrable (fun _ : ℝ => B) volume 0 b := intervalIntegrable_const
  have hint_nc : IntervalIntegrable (fun _ : ℝ => -B) volume 0 b := intervalIntegrable_const
  have hhi : (∫ u in (0 : ℝ)..b, f u) ≤ B * b := by
    calc
      (∫ u in (0 : ℝ)..b, f u) ≤ ∫ _ in (0 : ℝ)..b, B :=
        intervalIntegral.integral_mono_on hb hint_f hint_c fun u hu => (abs_le.mp (hbound u hu)).2
      _ = B * b := by simp [mul_comm]
  have hlo : -(B * b) ≤ ∫ u in (0 : ℝ)..b, f u := by
    calc
      -(B * b) = ∫ _ in (0 : ℝ)..b, (-B) := by simp [mul_comm]
      _ ≤ ∫ u in (0 : ℝ)..b, f u :=
        intervalIntegral.integral_mono_on hb hint_nc hint_f fun u hu => (abs_le.mp (hbound u hu)).1
  exact abs_le.mpr ⟨hlo, hhi⟩

private def laplaceK (p : ℝ) : ℝ := 1 / p + 1 / (1 - p)

private def laplaceCw (p : ℝ) : ℝ := 2 / Real.sqrt (p * (1 - p))

private def laplaceCR (p : ℝ) : ℝ := 2 * (laplaceK p ^ 2 + laplaceK p ^ 4)

private def laplaceCcen (p : ℝ) : ℝ := 2 * laplaceCw p ^ 2 + 3 * laplaceCR p

private theorem abs_binomialLaplaceIntegrand_sub_model_le
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ}
    (hsS₁ : max 1 (max (2 * laplaceK p) (2 * (laplaceCw p + laplaceCR p))) ≤ fourthSqrt n)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (fourthSqrt n)) :
    |binomialLaplaceIntegrand p n (Nat.floor ((n : ℝ) * p)) u -
        binomialLaplaceModel p n (Nat.floor ((n : ℝ) * p)) u| ≤
      laplaceCcen p * fourthSqrt n ^ 6 / (n : ℝ) := by
  have hp_pos : 0 < p := hp.1
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp.2
  have hpq_pos : 0 < p * (1 - p) := mul_pos hp_pos hq_pos
  have hσ_pos : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.mpr hpq_pos
  have hK_pos : 0 < laplaceK p := by unfold laplaceK; positivity
  set s : ℝ := fourthSqrt n with hs_def
  clear_value s
  have hs1 : 1 ≤ s := (le_max_left _ _).trans hsS₁
  have hs_pos : 0 < s := by linarith only [hs1]
  have hs_2K : 2 * laplaceK p ≤ s :=
    (le_trans (le_max_left _ _) (le_max_right _ _)).trans hsS₁
  have hs_2C : 2 * (laplaceCw p + laplaceCR p) ≤ s :=
    (le_trans (le_max_right _ _) (le_max_right _ _)).trans hsS₁
  have hnR_eq : (n : ℝ) = s ^ 16 := by rw [hs_def, fourthSqrt_pow_sixteen]
  have hsqrt_eq : Real.sqrt (n : ℝ) = s ^ 8 := by rw [hs_def, fourthSqrt_pow_eight]
  have hnR_ge_one : 1 ≤ (n : ℝ) := by rw [hnR_eq]; exact one_le_pow₀ hs1
  have hn1 : 1 ≤ n := by exact_mod_cast hnR_ge_one
  have hnR_pos : 0 < (n : ℝ) := by linarith only [hnR_ge_one]
  have hn_sqrt_pos : 0 < Real.sqrt (n : ℝ) := by rw [hsqrt_eq]; positivity
  set k : ℕ := Nat.floor ((n : ℝ) * p) with hk_def
  have hk_le_np : (k : ℝ) ≤ (n : ℝ) * p := Nat.floor_le (by positivity)
  have hnp_lt_k1 : (n : ℝ) * p < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  clear_value k
  set m : ℕ := n - 1 - k with hm_def
  have hk_lt_n : k < n := (Nat.cast_lt (α := ℝ)).mp (by nlinarith only [hp.2, hnR_pos, hk_le_np])
  have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by
    have : m ≤ n := by omega
    exact_mod_cast this
  have hmR_eq : (m : ℝ) = (n : ℝ) - 1 - (k : ℝ) := by
    rw [hm_def, Nat.cast_sub (by omega : k ≤ n - 1), Nat.cast_sub hn1, Nat.cast_one]
  set σ : ℝ := Real.sqrt (p * (1 - p)) with hσ_def
  have hσ_sq : σ ^ 2 = p * (1 - p) := by rw [hσ_def]; exact Real.sq_sqrt hpq_pos.le
  have hσ_le_one : σ ≤ 1 := by
    rw [hσ_def, Real.sqrt_le_one]
    nlinarith only [hp_pos, hq_pos]
  set z₁ : ℝ := σ * u / (p * Real.sqrt (n : ℝ)) with hz₁_def
  set z₂ : ℝ := -(σ * u / ((1 - p) * Real.sqrt (n : ℝ))) with hz₂_def
  have hz₁_nn : 0 ≤ z₁ := by
    rw [hz₁_def]; exact div_nonneg (mul_nonneg hσ_pos.le hu.1) (by positivity)
  have hz₂_np : z₂ ≤ 0 := by
    rw [hz₂_def]; exact neg_nonpos.mpr (div_nonneg (mul_nonneg hσ_pos.le hu.1) (by positivity))
  have hs7 : s ≤ s ^ 7 := le_self_pow₀ hs1 (by norm_num)
  have hz₁_bound : z₁ ≤ laplaceK p * u / Real.sqrt (n : ℝ) := by
    rw [hz₁_def, div_le_div_iff₀ (by positivity) hn_sqrt_pos]
    have hσp : σ / p ≤ laplaceK p := by
      unfold laplaceK
      have h1p : σ / p ≤ 1 / p := div_le_div_of_nonneg_right hσ_le_one hp_pos.le
      have hq_inv : 0 ≤ 1 / (1 - p) := by positivity
      linarith only [h1p, hq_inv]
    rw [div_le_iff₀ hp_pos] at hσp
    have hm := mul_le_mul_of_nonneg_right hσp (mul_nonneg hu.1 hn_sqrt_pos.le)
    linarith only [hm]
  have hz₂_bound : -z₂ ≤ laplaceK p * u / Real.sqrt (n : ℝ) := by
    rw [hz₂_def, neg_neg, div_le_div_iff₀ (by positivity) hn_sqrt_pos]
    have hσq : σ / (1 - p) ≤ laplaceK p := by
      unfold laplaceK
      have h1q : σ / (1 - p) ≤ 1 / (1 - p) := div_le_div_of_nonneg_right hσ_le_one hq_pos.le
      have hp_inv : 0 ≤ 1 / p := by positivity
      linarith only [h1q, hp_inv]
    rw [div_le_iff₀ hq_pos] at hσq
    have hm := mul_le_mul_of_nonneg_right hσq (mul_nonneg hu.1 hn_sqrt_pos.le)
    linarith only [hm]
  have hKu_half : laplaceK p * u / Real.sqrt (n : ℝ) ≤ 1 / 2 := by
    rw [hsqrt_eq, div_le_div_iff₀ (by positivity) two_pos]
    have h1 : 2 * laplaceK p * u ≤ 2 * laplaceK p * s :=
      mul_le_mul_of_nonneg_left hu.2 (by positivity)
    have h2 : 2 * laplaceK p * s ≤ s * s := mul_le_mul_of_nonneg_right hs_2K hs_pos.le
    have h3 : s * s ≤ s * s ^ 7 := mul_le_mul_of_nonneg_left hs7 hs_pos.le
    have h4 : s * s ^ 7 = s ^ 8 * 1 := by ring
    linarith only [h1, h2, h3, h4]
  have hz₁_mem : z₁ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
    ⟨by linarith only [hz₁_nn], hz₁_bound.trans hKu_half⟩
  have hz₂_mem : z₂ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
    ⟨by have h := hz₂_bound.trans hKu_half; linarith only [h], by linarith only [hz₂_np]⟩
  have hfeq :
      binomialLaplaceIntegrand p n k u =
        Real.exp ((k : ℝ) * Real.log (1 + z₁) + (m : ℝ) * Real.log (1 + z₂)) := by
    unfold binomialLaplaceIntegrand
    rw [← hm_def, ← hσ_def]
    have hsub_z₂ :
        1 - σ * u / ((1 - p) * Real.sqrt (n : ℝ)) = 1 + z₂ := by rw [hz₂_def]; ring
    rw [← hz₁_def, hsub_z₂, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by linarith only [hz₁_mem.1]), Real.exp_log (by linarith only [hz₂_mem.1])]
  clear_value m
  set θ : ℝ := (n : ℝ) * p - (k : ℝ) with hθ_def
  set η : ℝ := 1 - θ with hη_def
  have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by rw [hθ_def]; linarith only [hk_le_np], by rw [hθ_def]; linarith only [hnp_lt_k1]⟩
  have hη_mem : η ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by rw [hη_def]; linarith only [hθ_mem.2], by rw [hη_def]; linarith only [hθ_mem.1]⟩
  set r₁ : ℝ := Real.log (1 + z₁) - (z₁ - z₁ ^ 2 / 2 + z₁ ^ 3 / 3) with hr₁_def
  set r₂ : ℝ := Real.log (1 + z₂) - (z₂ - z₂ ^ 2 / 2 + z₂ ^ 3 / 3) with hr₂_def
  set R : ℝ :=
    (k : ℝ) * r₁ + (m : ℝ) * r₂ +
      θ * (z₁ ^ 2 / 2 - z₁ ^ 3 / 3) + η * (z₂ ^ 2 / 2 - z₂ ^ 3 / 3) with hR_def
  set w : ℝ := binomialLaplaceLinearTerm p n k u with hw_def
  have hsqrt_prod : Real.sqrt ((n : ℝ) * (p * (1 - p))) = Real.sqrt (n : ℝ) * σ := by
    rw [hσ_def]
    exact Real.sqrt_mul (Nat.cast_nonneg n) _
  have hpoly_id :
      (k : ℝ) * Real.log (1 + z₁) + (m : ℝ) * Real.log (1 + z₂) =
        -u ^ 2 / 2 + w + R := by
    have hlog₁ : Real.log (1 + z₁) = r₁ + (z₁ - z₁ ^ 2 / 2 + z₁ ^ 3 / 3) := by
      rw [hr₁_def]; ring
    have hlog₂ : Real.log (1 + z₂) = r₂ + (z₂ - z₂ ^ 2 / 2 + z₂ ^ 3 / 3) := by
      rw [hr₂_def]; ring
    have hk_sub : (k : ℝ) = (n : ℝ) * p - θ := by rw [hθ_def]; ring
    have hm_sub : (m : ℝ) = (n : ℝ) * (1 - p) - η := by
      rw [hmR_eq, hη_def, hθ_def]; ring
    have h_lin : ((n : ℝ) * p) * z₁ + ((n : ℝ) * (1 - p)) * z₂ = 0 := by
      rw [hz₁_def, hz₂_def]
      field_simp [hp_pos.ne', hq_pos.ne', hn_sqrt_pos.ne']
      ring
    have h_quad :
        -((n : ℝ) * p) * (z₁ ^ 2 / 2) - ((n : ℝ) * (1 - p)) * (z₂ ^ 2 / 2) =
          -u ^ 2 / 2 := by
      rw [hz₁_def, hz₂_def, neg_sq]
      simp_rw [div_pow, mul_pow]
      rw [hσ_sq, Real.sq_sqrt hnR_pos.le]
      field_simp [hp_pos.ne', hq_pos.ne', hnR_pos.ne']
      ring
    have h_cub :
        -θ * z₁ - η * z₂ + ((n : ℝ) * p) * (z₁ ^ 3 / 3) +
            ((n : ℝ) * (1 - p)) * (z₂ ^ 3 / 3) = w := by
      rw [hz₁_def, hz₂_def, hw_def]
      unfold binomialLaplaceLinearTerm
      rw [← hθ_def, hη_def, hsqrt_prod, neg_pow]
      simp_rw [div_pow, mul_pow]
      rw [show σ ^ 3 = σ * σ ^ 2 by ring, hσ_sq,
        show Real.sqrt (n : ℝ) ^ 3 = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) ^ 2 by ring,
        Real.sq_sqrt hnR_pos.le]
      field_simp [hp_pos.ne', hq_pos.ne', hn_sqrt_pos.ne', hnR_pos.ne', hσ_pos.ne']
      rw [hσ_sq]
      ring
    rw [hlog₁, hlog₂]
    calc
      (k : ℝ) * (r₁ + (z₁ - z₁ ^ 2 / 2 + z₁ ^ 3 / 3)) +
          (m : ℝ) * (r₂ + (z₂ - z₂ ^ 2 / 2 + z₂ ^ 3 / 3)) =
        (k : ℝ) * r₁ + (m : ℝ) * r₂ +
          ((k : ℝ) * (z₁ - z₁ ^ 2 / 2 + z₁ ^ 3 / 3) +
            (m : ℝ) * (z₂ - z₂ ^ 2 / 2 + z₂ ^ 3 / 3)) := by ring
      _ = (k : ℝ) * r₁ + (m : ℝ) * r₂ +
          ((((n : ℝ) * p) * z₁ + ((n : ℝ) * (1 - p)) * z₂) +
            (-((n : ℝ) * p) * (z₁ ^ 2 / 2) - ((n : ℝ) * (1 - p)) * (z₂ ^ 2 / 2)) +
            (-θ * z₁ - η * z₂ + ((n : ℝ) * p) * (z₁ ^ 3 / 3) +
              ((n : ℝ) * (1 - p)) * (z₂ ^ 3 / 3)) +
            (θ * (z₁ ^ 2 / 2 - z₁ ^ 3 / 3) + η * (z₂ ^ 2 / 2 - z₂ ^ 3 / 3))) := by
        congr 1
        rw [hk_sub, hm_sub]
        ring
      _ = -u ^ 2 / 2 + w + R := by
        rw [h_lin, h_quad, h_cub, hR_def]
        ring
  obtain ⟨hr₁_lo, hr₁_hi⟩ := log_one_add_cubic_bounds hz₁_mem
  obtain ⟨hr₂_lo, hr₂_hi⟩ := log_one_add_cubic_bounds hz₂_mem
  rw [← hr₁_def] at hr₁_lo hr₁_hi
  rw [← hr₂_def] at hr₂_lo hr₂_hi
  clear_value z₁ z₂ r₁ r₂ η
  have hr₁_abs : |r₁| ≤ (1 / 2 : ℝ) * z₁ ^ 4 := by
    have hz4 : 0 ≤ z₁ ^ 4 := by positivity
    exact abs_le.mpr ⟨by linarith only [hr₁_lo], by linarith only [hr₁_hi, hz4]⟩
  have hr₂_abs : |r₂| ≤ (1 / 2 : ℝ) * z₂ ^ 4 := by
    have hz4 : 0 ≤ z₂ ^ 4 := by positivity
    exact abs_le.mpr ⟨by linarith only [hr₂_lo], by linarith only [hr₂_hi, hz4]⟩
  have hKs_bound₁ : |z₁| ≤ laplaceK p * s / Real.sqrt (n : ℝ) := by
    rw [abs_of_nonneg hz₁_nn]
    exact hz₁_bound.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu.2 hK_pos.le) hn_sqrt_pos.le)
  have hKs_bound₂ : |z₂| ≤ laplaceK p * s / Real.sqrt (n : ℝ) := by
    rw [abs_of_nonpos hz₂_np]
    exact hz₂_bound.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu.2 hK_pos.le) hn_sqrt_pos.le)
  have hz₁_sq_le : z₁ ^ 2 ≤ laplaceK p ^ 2 * s ^ 2 / (n : ℝ) := by
    calc
      z₁ ^ 2 = |z₁| ^ 2 := (sq_abs z₁).symm
      _ ≤ (laplaceK p * s / Real.sqrt (n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hKs_bound₁ 2
      _ = laplaceK p ^ 2 * s ^ 2 / (n : ℝ) := by
        rw [div_pow, mul_pow, Real.sq_sqrt hnR_pos.le]
  have hz₂_sq_le : z₂ ^ 2 ≤ laplaceK p ^ 2 * s ^ 2 / (n : ℝ) := by
    calc
      z₂ ^ 2 = |z₂| ^ 2 := (sq_abs z₂).symm
      _ ≤ (laplaceK p * s / Real.sqrt (n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hKs_bound₂ 2
      _ = laplaceK p ^ 2 * s ^ 2 / (n : ℝ) := by
        rw [div_pow, mul_pow, Real.sq_sqrt hnR_pos.le]
  have hz₁_pow4_le : (k : ℝ) * |r₁| ≤ laplaceK p ^ 4 * s ^ 4 / (n : ℝ) := by
    have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_lt_n.le
    have hz4 : z₁ ^ 4 ≤ (laplaceK p ^ 2 * s ^ 2 / (n : ℝ)) ^ 2 := by
      calc
        z₁ ^ 4 = (z₁ ^ 2) ^ 2 := by ring
        _ ≤ (laplaceK p ^ 2 * s ^ 2 / (n : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) hz₁_sq_le 2
    calc
      (k : ℝ) * |r₁| ≤ (n : ℝ) * ((1 / 2 : ℝ) * z₁ ^ 4) :=
        mul_le_mul hk_le_n hr₁_abs (abs_nonneg _) hnR_pos.le
      _ ≤ (n : ℝ) * ((1 / 2 : ℝ) * (laplaceK p ^ 2 * s ^ 2 / (n : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz4 (by norm_num)) hnR_pos.le
      _ = (1 / 2 : ℝ) * (laplaceK p ^ 4 * s ^ 4 / (n : ℝ)) := by
        field_simp [hnR_pos.ne']
      _ ≤ laplaceK p ^ 4 * s ^ 4 / (n : ℝ) := by
        have hnn : 0 ≤ laplaceK p ^ 4 * s ^ 4 / (n : ℝ) := by positivity
        linarith only [hnn]
  have hz₂_pow4_le : (m : ℝ) * |r₂| ≤ laplaceK p ^ 4 * s ^ 4 / (n : ℝ) := by
    have hz4 : z₂ ^ 4 ≤ (laplaceK p ^ 2 * s ^ 2 / (n : ℝ)) ^ 2 := by
      calc
        z₂ ^ 4 = (z₂ ^ 2) ^ 2 := by ring
        _ ≤ (laplaceK p ^ 2 * s ^ 2 / (n : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) hz₂_sq_le 2
    calc
      (m : ℝ) * |r₂| ≤ (n : ℝ) * ((1 / 2 : ℝ) * z₂ ^ 4) :=
        mul_le_mul hm_le_n hr₂_abs (abs_nonneg _) hnR_pos.le
      _ ≤ (n : ℝ) * ((1 / 2 : ℝ) * (laplaceK p ^ 2 * s ^ 2 / (n : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz4 (by norm_num)) hnR_pos.le
      _ = (1 / 2 : ℝ) * (laplaceK p ^ 4 * s ^ 4 / (n : ℝ)) := by
        field_simp [hnR_pos.ne']
      _ ≤ laplaceK p ^ 4 * s ^ 4 / (n : ℝ) := by
        have hnn : 0 ≤ laplaceK p ^ 4 * s ^ 4 / (n : ℝ) := by positivity
        linarith only [hnn]
  have hq_sub₁ : |z₁ ^ 2 / 2 - z₁ ^ 3 / 3| ≤ z₁ ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith only [hz₁_mem.1, hz₁_mem.2, sq_nonneg z₁]
  have hq_sub₂ : |z₂ ^ 2 / 2 - z₂ ^ 3 / 3| ≤ z₂ ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith only [hz₂_mem.1, hz₂_mem.2, sq_nonneg z₂]
  have hs2_le_s6 : s ^ 2 ≤ s ^ 6 := pow_le_pow_right₀ hs1 (by norm_num)
  have hs4_le_s6 : s ^ 4 ≤ s ^ 6 := pow_le_pow_right₀ hs1 (by norm_num)
  have hR_abs : |R| ≤ laplaceCR p * s ^ 6 / (n : ℝ) := by
    have htri1 :
        |R| ≤ (k : ℝ) * |r₁| + (m : ℝ) * |r₂| +
          θ * |z₁ ^ 2 / 2 - z₁ ^ 3 / 3| + η * |z₂ ^ 2 / 2 - z₂ ^ 3 / 3| := by
      rw [hR_def]
      have ha1 := abs_add_le
        ((k : ℝ) * r₁ + (m : ℝ) * r₂ + θ * (z₁ ^ 2 / 2 - z₁ ^ 3 / 3))
        (η * (z₂ ^ 2 / 2 - z₂ ^ 3 / 3))
      have ha2 := abs_add_le ((k : ℝ) * r₁ + (m : ℝ) * r₂) (θ * (z₁ ^ 2 / 2 - z₁ ^ 3 / 3))
      have ha3 := abs_add_le ((k : ℝ) * r₁) ((m : ℝ) * r₂)
      have hm1 : |(k : ℝ) * r₁| = (k : ℝ) * |r₁| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
      have hm2 : |(m : ℝ) * r₂| = (m : ℝ) * |r₂| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
      have hm3 : |θ * (z₁ ^ 2 / 2 - z₁ ^ 3 / 3)| = θ * |z₁ ^ 2 / 2 - z₁ ^ 3 / 3| := by
        rw [abs_mul, abs_of_nonneg hθ_mem.1]
      have hm4 : |η * (z₂ ^ 2 / 2 - z₂ ^ 3 / 3)| = η * |z₂ ^ 2 / 2 - z₂ ^ 3 / 3| := by
        rw [abs_mul, abs_of_nonneg hη_mem.1]
      linarith only [ha1, ha2, ha3, hm1, hm2, hm3, hm4]
    have hθ₁ : θ * |z₁ ^ 2 / 2 - z₁ ^ 3 / 3| ≤ laplaceK p ^ 2 * s ^ 2 / (n : ℝ) := by
      calc
        θ * |z₁ ^ 2 / 2 - z₁ ^ 3 / 3| ≤ 1 * z₁ ^ 2 :=
          mul_le_mul hθ_mem.2 hq_sub₁ (abs_nonneg _) zero_le_one
        _ ≤ laplaceK p ^ 2 * s ^ 2 / (n : ℝ) := by simpa using hz₁_sq_le
    have hη₂ : η * |z₂ ^ 2 / 2 - z₂ ^ 3 / 3| ≤ laplaceK p ^ 2 * s ^ 2 / (n : ℝ) := by
      calc
        η * |z₂ ^ 2 / 2 - z₂ ^ 3 / 3| ≤ 1 * z₂ ^ 2 :=
          mul_le_mul hη_mem.2 hq_sub₂ (abs_nonneg _) zero_le_one
        _ ≤ laplaceK p ^ 2 * s ^ 2 / (n : ℝ) := by simpa using hz₂_sq_le
    have hsum_R : |R| ≤ (2 * laplaceK p ^ 2 * s ^ 2 + 2 * laplaceK p ^ 4 * s ^ 4) / (n : ℝ) := by
      have hcomb_eq :
          laplaceK p ^ 4 * s ^ 4 / (n : ℝ) + laplaceK p ^ 4 * s ^ 4 / (n : ℝ) +
            laplaceK p ^ 2 * s ^ 2 / (n : ℝ) + laplaceK p ^ 2 * s ^ 2 / (n : ℝ) =
            (2 * laplaceK p ^ 2 * s ^ 2 + 2 * laplaceK p ^ 4 * s ^ 4) / (n : ℝ) := by ring
      linarith only [htri1, hz₁_pow4_le, hz₂_pow4_le, hθ₁, hη₂, hcomb_eq]
    refine hsum_R.trans ?_
    unfold laplaceCR
    apply div_le_div_of_nonneg_right _ hnR_pos.le
    have hm1 := mul_le_mul_of_nonneg_left hs2_le_s6 (sq_nonneg (laplaceK p))
    have hm2 := mul_le_mul_of_nonneg_left hs4_le_s6 (show 0 ≤ laplaceK p ^ 4 by positivity)
    linarith only [hm1, hm2]
  clear_value R
  have hw_abs : |w| ≤ laplaceCw p * s ^ 3 / Real.sqrt (n : ℝ) := by
    rw [hw_def]
    unfold binomialLaplaceLinearTerm laplaceCw
    rw [← hθ_def, ← hσ_def, hsqrt_prod, abs_mul, abs_of_pos (by positivity)]
    have hpθ_abs : |p - θ| ≤ 1 :=
      abs_le.mpr ⟨by linarith only [hp.1, hθ_mem.2], by linarith only [hp.2, hθ_mem.1]⟩
    have h12p_abs : |(1 - 2 * p) / 3| ≤ 1 :=
      abs_le.mpr ⟨by linarith only [hp.2], by linarith only [hp.1]⟩
    have hu_s3 : u ≤ s ^ 3 := hu.2.trans (le_self_pow₀ hs1 (by norm_num))
    have hu3_s3 : u ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ hu.1 hu.2 3
    have hpoly_abs :
        |(p - θ) * u + (1 - 2 * p) / 3 * u ^ 3| ≤ 2 * s ^ 3 := by
      have h1 : |(p - θ) * u| ≤ s ^ 3 := by
        rw [abs_mul, abs_of_nonneg hu.1]
        calc
          |p - θ| * u ≤ 1 * s ^ 3 := mul_le_mul hpθ_abs hu_s3 hu.1 zero_le_one
          _ = s ^ 3 := one_mul _
      have h2 : |(1 - 2 * p) / 3 * u ^ 3| ≤ s ^ 3 := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hu.1 3)]
        calc
          |(1 - 2 * p) / 3| * u ^ 3 ≤ 1 * s ^ 3 :=
            mul_le_mul h12p_abs hu3_s3 (pow_nonneg hu.1 3) zero_le_one
          _ = s ^ 3 := one_mul _
      have ha := abs_add_le ((p - θ) * u) ((1 - 2 * p) / 3 * u ^ 3)
      linarith only [ha, h1, h2]
    calc
      1 / (Real.sqrt (n : ℝ) * σ) * |(p - θ) * u + (1 - 2 * p) / 3 * u ^ 3| ≤
          1 / (Real.sqrt (n : ℝ) * σ) * (2 * s ^ 3) :=
        mul_le_mul_of_nonneg_left hpoly_abs (by positivity)
      _ = 2 / σ * s ^ 3 / Real.sqrt (n : ℝ) := by
        field_simp [hn_sqrt_pos.ne', hσ_pos.ne']
  have hmodel_eq : binomialLaplaceModel p n k u = Real.exp (-u ^ 2 / 2) * (1 + w) := by
    unfold binomialLaplaceModel
    rw [← hw_def]
  clear_value w θ σ
  have hw_sq : w ^ 2 ≤ laplaceCw p ^ 2 * s ^ 6 / (n : ℝ) := by
    calc
      w ^ 2 = |w| ^ 2 := (sq_abs w).symm
      _ ≤ (laplaceCw p * s ^ 3 / Real.sqrt (n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hw_abs 2
      _ = laplaceCw p ^ 2 * s ^ 6 / (n : ℝ) := by
        rw [div_pow, mul_pow, Real.sq_sqrt hnR_pos.le]
        ring
  have hwR_half : |w| + |R| ≤ 1 / 2 := by
    have hw_s : |w| ≤ laplaceCw p / s := by
      refine hw_abs.trans ?_
      rw [hsqrt_eq, div_le_div_iff₀ (by positivity) hs_pos]
      have hs48 : s ^ 4 ≤ s ^ 8 := pow_le_pow_right₀ hs1 (by norm_num)
      have hCw_nn : 0 ≤ laplaceCw p := by unfold laplaceCw; positivity
      have hm := mul_le_mul_of_nonneg_left hs48 hCw_nn
      have hr : laplaceCw p * s ^ 3 * s = laplaceCw p * s ^ 4 := by ring
      linarith only [hm, hr]
    have hR_s : |R| ≤ laplaceCR p / s := by
      refine hR_abs.trans ?_
      rw [hnR_eq, div_le_div_iff₀ (by positivity) hs_pos]
      have hs716 : s ^ 7 ≤ s ^ 16 := pow_le_pow_right₀ hs1 (by norm_num)
      have hCR_nn : 0 ≤ laplaceCR p := by unfold laplaceCR laplaceK; positivity
      have hm := mul_le_mul_of_nonneg_left hs716 hCR_nn
      have hr : laplaceCR p * s ^ 6 * s = laplaceCR p * s ^ 7 := by ring
      linarith only [hm, hr]
    have hsum_s : (laplaceCw p + laplaceCR p) / s ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hs_pos two_pos]
      linarith only [hs_2C]
    have hr : laplaceCw p / s + laplaceCR p / s = (laplaceCw p + laplaceCR p) / s := by ring
    linarith only [hw_s, hR_s, hsum_s, hr]
  have hy_half : w + R ≤ 1 / 2 := by
    have h1 := le_abs_self w
    have h2 := le_abs_self R
    linarith only [h1, h2, hwR_half]
  have hR_le_one : |R| ≤ 1 := by
    have h1 := abs_nonneg w
    linarith only [h1, hwR_half]
  obtain ⟨hexp_lo, hexp_hi⟩ := exp_sub_one_sub_bounds hy_half
  have hR2_le : R ^ 2 ≤ |R| := by
    rw [← sq_abs]
    have h1 := abs_nonneg R
    nlinarith only [h1, hR_le_one]
  have hexp_diff :
      |Real.exp (w + R) - (1 + w)| ≤ laplaceCcen p * s ^ 6 / (n : ℝ) := by
    have hquad_2 : (w + R) ^ 2 ≤ 2 * w ^ 2 + 2 * |R| := by
      have h1 := sq_nonneg (w - R)
      nlinarith only [h1, hR2_le]
    have habs_exp : |Real.exp (w + R) - (1 + w)| ≤ 2 * w ^ 2 + 3 * |R| := by
      rw [abs_le]
      constructor
      · have h1 := neg_abs_le R
        have h2 := sq_nonneg w
        have h3 := abs_nonneg R
        linarith only [hexp_lo, h1, h2, h3]
      · have h1 := le_abs_self R
        linarith only [hexp_hi, hquad_2, h1]
    refine habs_exp.trans ?_
    unfold laplaceCcen
    calc
      2 * w ^ 2 + 3 * |R| ≤
          2 * (laplaceCw p ^ 2 * s ^ 6 / (n : ℝ)) + 3 * (laplaceCR p * s ^ 6 / (n : ℝ)) := by
        linarith only [hw_sq, hR_abs]
      _ = (2 * laplaceCw p ^ 2 + 3 * laplaceCR p) * s ^ 6 / (n : ℝ) := by ring
  rw [hfeq, hpoly_id, hmodel_eq]
  have hfactor :
      Real.exp (-u ^ 2 / 2 + w + R) - Real.exp (-u ^ 2 / 2) * (1 + w) =
        Real.exp (-u ^ 2 / 2) * (Real.exp (w + R) - (1 + w)) := by
    rw [show -u ^ 2 / 2 + w + R = -u ^ 2 / 2 + (w + R) by ring, Real.exp_add]
    ring
  rw [hfactor, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp_u_le : Real.exp (-u ^ 2 / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have h1 := sq_nonneg u
    linarith only [h1]
  calc
    Real.exp (-u ^ 2 / 2) * |Real.exp (w + R) - (1 + w)| ≤
        1 * (laplaceCcen p * s ^ 6 / (n : ℝ)) :=
      mul_le_mul hexp_u_le hexp_diff (abs_nonneg _) zero_le_one
    _ = laplaceCcen p * s ^ 6 / (n : ℝ) := one_mul _

/-- On `[0, fourthSqrt n]`, the `√n`-scaled difference between `binomialLaplaceIntegrand`
and `binomialLaplaceModel` converges to `0`. -/
theorem tendsto_sqrt_mul_central_laplace_error_zero
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto
      (fun n : ℕ =>
        Real.sqrt (n : ℝ) *
          ((1 / Real.sqrt (2 * Real.pi)) *
            ((∫ u in (0 : ℝ)..fourthSqrt n,
                binomialLaplaceIntegrand p n (Nat.floor ((n : ℝ) * p)) u) -
              ∫ u in (0 : ℝ)..fourthSqrt n,
                binomialLaplaceModel p n (Nat.floor ((n : ℝ) * p)) u)))
      atTop (𝓝 0) := by
  have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hzero :
      Tendsto (fun n : ℕ => laplaceCcen p / Real.sqrt (2 * Real.pi) * (1 / fourthSqrt n))
        atTop (𝓝 0) := by
    have h := tendsto_inv_fourthSqrt_zero.const_mul (laplaceCcen p / Real.sqrt (2 * Real.pi))
    rwa [mul_zero] at h
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [tendsto_fourthSqrt_atTop.eventually_ge_atTop
    (max 1 (max (2 * laplaceK p) (2 * (laplaceCw p + laplaceCR p))))] with n hsS₁
  have hs1 : 1 ≤ fourthSqrt n := (le_max_left _ _).trans hsS₁
  have hs_pos : 0 < fourthSqrt n := by linarith only [hs1]
  have hint_f : IntervalIntegrable
      (binomialLaplaceIntegrand p n (Nat.floor ((n : ℝ) * p))) volume 0 (fourthSqrt n) := by
    unfold binomialLaplaceIntegrand
    exact Continuous.intervalIntegrable (by fun_prop) 0 _
  have hint_g : IntervalIntegrable
      (binomialLaplaceModel p n (Nat.floor ((n : ℝ) * p))) volume 0 (fourthSqrt n) := by
    unfold binomialLaplaceModel binomialLaplaceLinearTerm
    exact Continuous.intervalIntegrable (by fun_prop) 0 _
  rw [← intervalIntegral.integral_sub hint_f hint_g]
  have hint_abs :=
    abs_intervalIntegral_le_of_abs_le_const hs_pos.le
      (by unfold binomialLaplaceIntegrand binomialLaplaceModel binomialLaplaceLinearTerm; fun_prop)
      (fun u hu => abs_binomialLaplaceIntegrand_sub_model_le hp hsS₁ hu)
  have hnorm_eq :
      ‖Real.sqrt (n : ℝ) * ((1 / Real.sqrt (2 * Real.pi)) *
        ∫ u in (0 : ℝ)..fourthSqrt n,
          binomialLaplaceIntegrand p n (Nat.floor ((n : ℝ) * p)) u -
            binomialLaplaceModel p n (Nat.floor ((n : ℝ) * p)) u)‖ =
      Real.sqrt (n : ℝ) * ((1 / Real.sqrt (2 * Real.pi)) *
        |∫ u in (0 : ℝ)..fourthSqrt n,
          binomialLaplaceIntegrand p n (Nat.floor ((n : ℝ) * p)) u -
            binomialLaplaceModel p n (Nat.floor ((n : ℝ) * p)) u|) := by
    have h1 : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
    have h2 : 0 < 1 / Real.sqrt (2 * Real.pi) := one_div_pos.mpr h2pi_pos
    set I := ∫ u in (0 : ℝ)..fourthSqrt n,
      binomialLaplaceIntegrand p n (Nat.floor ((n : ℝ) * p)) u -
        binomialLaplaceModel p n (Nat.floor ((n : ℝ) * p)) u
    clear_value I
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h1, abs_of_pos h2]
  rw [hnorm_eq]
  calc
    Real.sqrt (n : ℝ) * ((1 / Real.sqrt (2 * Real.pi)) *
        |∫ u in (0 : ℝ)..fourthSqrt n,
          binomialLaplaceIntegrand p n (Nat.floor ((n : ℝ) * p)) u -
            binomialLaplaceModel p n (Nat.floor ((n : ℝ) * p)) u|) ≤
      Real.sqrt (n : ℝ) * ((1 / Real.sqrt (2 * Real.pi)) *
        (laplaceCcen p * fourthSqrt n ^ 6 / (n : ℝ) * fourthSqrt n)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hint_abs (by positivity)) (Real.sqrt_nonneg _)
    _ = laplaceCcen p / Real.sqrt (2 * Real.pi) * (1 / fourthSqrt n) := by
      rw [← fourthSqrt_pow_eight, ← fourthSqrt_pow_sixteen]
      field_simp [h2pi_pos.ne', hs_pos.ne']

/-! ## 5. Exact evaluation of the model integral and cancellation of `θ_n` -/

private theorem integral_zero_to_exp_neg_sq_div_two (s : ℝ) :
    (1 / Real.sqrt (2 * Real.pi)) * (∫ u in (0 : ℝ)..s, Real.exp (-u ^ 2 / 2)) =
      gaussianCDF s - 1 / 2 := by
  have hsub := gaussianCDF_sub_eq_integral 0 s
  rw [gaussianCDF_zero_eq_half] at hsub
  have hpdf :
      (fun u : ℝ => gaussianPDFReal 0 1 u) =
        fun u : ℝ => (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-u ^ 2 / 2) := by
    funext u
    rw [gaussianPDFReal_std_eq, gaussianPDFReal_zero_eq]
  rw [hpdf, intervalIntegral.integral_const_mul] at hsub
  linarith

private theorem integral_zero_to_id_mul_exp_neg_sq_div_two (s : ℝ) :
    (∫ u in (0 : ℝ)..s, u * Real.exp (-u ^ 2 / 2)) = 1 - Real.exp (-s ^ 2 / 2) := by
  let F : ℝ → ℝ := fun t => -Real.exp (-t ^ 2 / 2)
  have hderiv : ∀ t : ℝ, HasDerivAt F (t * Real.exp (-t ^ 2 / 2)) t := by
    intro t
    have hq : HasDerivAt (fun v : ℝ => -v ^ 2 / 2) (-t) t := by
      refine ((hasDerivAt_pow 2 t).neg.div_const 2).congr_deriv ?_
      ring
    refine hq.exp.neg.congr_deriv ?_
    ring
  have hint : IntervalIntegrable (fun u : ℝ => u * Real.exp (-u ^ 2 / 2)) volume 0 s :=
    Continuous.intervalIntegrable (by fun_prop) 0 s
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) hint]
  simp [F]
  ring

private theorem integral_zero_to_cube_mul_exp_neg_sq_div_two (s : ℝ) :
    (∫ u in (0 : ℝ)..s, u ^ 3 * Real.exp (-u ^ 2 / 2)) =
      2 - (s ^ 2 + 2) * Real.exp (-s ^ 2 / 2) := by
  let F : ℝ → ℝ := fun t => -(t ^ 2 + 2) * Real.exp (-t ^ 2 / 2)
  have hderiv : ∀ t : ℝ, HasDerivAt F (t ^ 3 * Real.exp (-t ^ 2 / 2)) t := by
    intro t
    have h1 : HasDerivAt (fun v : ℝ => -(v ^ 2 + 2)) (-2 * t) t := by
      refine (((hasDerivAt_pow 2 t).add_const 2).neg).congr_deriv ?_
      ring
    have h2 : HasDerivAt (fun v : ℝ => -v ^ 2 / 2) (-t) t := by
      refine ((hasDerivAt_pow 2 t).neg.div_const 2).congr_deriv ?_
      ring
    refine (h1.mul h2.exp).congr_deriv ?_
    ring
  have hint : IntervalIntegrable (fun u : ℝ => u ^ 3 * Real.exp (-u ^ 2 / 2)) volume 0 s :=
    Continuous.intervalIntegrable (by fun_prop) 0 s
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) hint]
  simp [F]
  ring

/-- Exact closed-form evaluation of `(1 / √(2π)) ∫_{0..s} binomialLaplaceModel p n k u du`. -/
theorem integral_binomialLaplaceModel (p : ℝ) (n k : ℕ) (s : ℝ) :
    (1 / Real.sqrt (2 * Real.pi)) *
        (∫ u in (0 : ℝ)..s, binomialLaplaceModel p n k u) =
      gaussianCDF s - 1 / 2 +
        1 / (Real.sqrt (2 * Real.pi) * Real.sqrt ((n : ℝ) * (p * (1 - p)))) *
          ((p - ((n : ℝ) * p - (k : ℝ))) * (1 - Real.exp (-s ^ 2 / 2)) +
            (1 - 2 * p) / 3 * (2 - (s ^ 2 + 2) * Real.exp (-s ^ 2 / 2))) := by
  set c₀ : ℝ := 1 / Real.sqrt ((n : ℝ) * (p * (1 - p)))
  set a₁ : ℝ := c₀ * (p - ((n : ℝ) * p - (k : ℝ)))
  set a₃ : ℝ := c₀ * ((1 - 2 * p) / 3)
  have hfun :
      binomialLaplaceModel p n k =
        fun u : ℝ =>
          Real.exp (-u ^ 2 / 2) +
            (a₁ * (u * Real.exp (-u ^ 2 / 2)) + a₃ * (u ^ 3 * Real.exp (-u ^ 2 / 2))) := by
    funext u
    unfold binomialLaplaceModel binomialLaplaceLinearTerm
    dsimp [c₀, a₁, a₃]
    ring
  have hint0 : IntervalIntegrable (fun u : ℝ => Real.exp (-u ^ 2 / 2)) volume 0 s :=
    Continuous.intervalIntegrable (by fun_prop) 0 s
  have hint1 : IntervalIntegrable (fun u : ℝ => u * Real.exp (-u ^ 2 / 2)) volume 0 s :=
    Continuous.intervalIntegrable (by fun_prop) 0 s
  have hint3 : IntervalIntegrable (fun u : ℝ => u ^ 3 * Real.exp (-u ^ 2 / 2)) volume 0 s :=
    Continuous.intervalIntegrable (by fun_prop) 0 s
  rw [hfun, intervalIntegral.integral_add hint0 ((hint1.const_mul a₁).add (hint3.const_mul a₃)),
    intervalIntegral.integral_add (hint1.const_mul a₁) (hint3.const_mul a₃),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_zero_to_id_mul_exp_neg_sq_div_two, integral_zero_to_cube_mul_exp_neg_sq_div_two]
  have h0 := integral_zero_to_exp_neg_sq_div_two s
  have hmul_add :
      (1 / Real.sqrt (2 * Real.pi)) *
          ((∫ u in (0 : ℝ)..s, Real.exp (-u ^ 2 / 2)) +
            (a₁ * (1 - Real.exp (-s ^ 2 / 2)) + a₃ * (2 - (s ^ 2 + 2) * Real.exp (-s ^ 2 / 2)))) =
        (1 / Real.sqrt (2 * Real.pi)) * (∫ u in (0 : ℝ)..s, Real.exp (-u ^ 2 / 2)) +
          (1 / Real.sqrt (2 * Real.pi)) *
            (a₁ * (1 - Real.exp (-s ^ 2 / 2)) +
              a₃ * (2 - (s ^ 2 + 2) * Real.exp (-s ^ 2 / 2))) := by ring
  rw [hmul_add, h0]
  dsimp [a₁, a₃, c₀]
  ring

/-- The `√n`-scaled model integral minus `gaussianCDF (bernoulliSumAtom p n ⌊n p⌋)`
converges to `(2 - p) / (3 √(2 π p (1 - p)))`. -/
theorem tendsto_sqrt_mul_model_sub_gaussianCDF
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto
      (fun n : ℕ =>
        Real.sqrt (n : ℝ) *
          ((1 / Real.sqrt (2 * Real.pi)) *
              (∫ u in (0 : ℝ)..fourthSqrt n,
                binomialLaplaceModel p n (Nat.floor ((n : ℝ) * p)) u) -
            gaussianCDF (bernoulliSumAtom p n (Nat.floor ((n : ℝ) * p)))))
      atTop
      (𝓝 ((2 - p) / (3 * Real.sqrt (2 * Real.pi * (p * (1 - p)))))) := by
  have hp_pos : 0 < p := hp.1
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp.2
  have hpq_pos : 0 < p * (1 - p) := mul_pos hp_pos hq_pos
  have hσ_pos : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.mpr hpq_pos
  have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  set L : ℝ := (2 - p) / (3 * Real.sqrt (2 * Real.pi * (p * (1 - p))))
  have hL_eq : L = (2 - p) / (3 * (Real.sqrt (2 * Real.pi) * Real.sqrt (p * (1 - p)))) := by
    dsimp [L]
    rw [Real.sqrt_mul (by positivity)]
  -- Show the difference from `L` tends to `0`.
  suffices hdiff :
      Tendsto
        (fun n : ℕ =>
          Real.sqrt (n : ℝ) *
              ((1 / Real.sqrt (2 * Real.pi)) *
                  (∫ u in (0 : ℝ)..fourthSqrt n,
                    binomialLaplaceModel p n (Nat.floor ((n : ℝ) * p)) u) -
                gaussianCDF (bernoulliSumAtom p n (Nat.floor ((n : ℝ) * p)))) - L)
        atTop (𝓝 0) by
    simpa using hdiff.add_const L
  have hexp_decay1 := tendsto_pow_eight_mul_exp_neg_sq_zero (show 0 < (1 / 4 : ℝ) by norm_num)
  have hinv_n : Tendsto (fun n : ℕ => 1 / fourthSqrt n ^ 16) atTop (𝓝 0) := by
    have h := tendsto_inv_fourthSqrt_zero.pow 16
    rw [zero_pow (by norm_num : 16 ≠ 0)] at h
    refine h.congr fun n => ?_
    rw [div_pow, one_pow]
  set Cexp : ℝ := 1 / Real.sqrt (2 * Real.pi) + 4 / (Real.sqrt (2 * Real.pi) * Real.sqrt (p * (1 - p)))
  set Ccub : ℝ := 1 / (6 * Real.sqrt (2 * Real.pi) * Real.sqrt (p * (1 - p)) ^ 3)
  have hzero :
      Tendsto
        (fun n : ℕ =>
          Cexp * (fourthSqrt n ^ 8 * Real.exp (-(1 / 4) * fourthSqrt n ^ 2)) +
            Ccub * (1 / fourthSqrt n ^ 16))
        atTop (𝓝 0) := by
    have h := (hexp_decay1.const_mul Cexp).add (hinv_n.const_mul Ccub)
    rwa [mul_zero, mul_zero, add_zero] at h
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [tendsto_fourthSqrt_atTop.eventually_ge_atTop 2] with n hs2
  set s : ℝ := fourthSqrt n
  have hs1 : 1 ≤ s := by linarith
  have hs_pos : 0 < s := by linarith
  have hnR_eq : (n : ℝ) = s ^ 16 := (fourthSqrt_pow_sixteen n).symm
  have hsqrt_eq : Real.sqrt (n : ℝ) = s ^ 8 := (fourthSqrt_pow_eight n).symm
  have hnR_pos : 0 < (n : ℝ) := by rw [hnR_eq]; positivity
  have hn_sqrt_pos : 0 < Real.sqrt (n : ℝ) := by rw [hsqrt_eq]; positivity
  set k : ℕ := Nat.floor ((n : ℝ) * p)
  set θ : ℝ := (n : ℝ) * p - (k : ℝ)
  have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by dsimp [θ]; linarith [Nat.floor_le (show 0 ≤ (n : ℝ) * p by positivity)],
     by dsimp [θ]; linarith [Nat.lt_floor_add_one ((n : ℝ) * p)]⟩
  set z : ℝ := θ / Real.sqrt ((n : ℝ) * (p * (1 - p)))
  have hz_nn : 0 ≤ z := div_nonneg hθ_mem.1 (by positivity)
  have hatom_eq : bernoulliSumAtom p n k = -z := by
    dsimp [z, θ]
    unfold bernoulliSumAtom
    ring
  have hcdf_atom :
      gaussianCDF (bernoulliSumAtom p n k) =
        1 / 2 - (1 / Real.sqrt (2 * Real.pi)) * ∫ t in (0 : ℝ)..z, Real.exp (-(t ^ 2 / 2)) := by
    rw [hatom_eq, gaussianCDF_neg]
    have h0z := integral_zero_to_exp_neg_sq_div_two z
    have hcongr :
        (∫ t in (0 : ℝ)..z, Real.exp (-t ^ 2 / 2)) =
          ∫ t in (0 : ℝ)..z, Real.exp (-(t ^ 2 / 2)) := by
      congr 1; funext t; congr 1; ring
    rw [← hcongr]
    linarith
  rw [integral_binomialLaplaceModel, hcdf_atom, hL_eq]
  have hsqrt_prod :
      Real.sqrt ((n : ℝ) * (p * (1 - p))) = Real.sqrt (n : ℝ) * Real.sqrt (p * (1 - p)) :=
    Real.sqrt_mul (Nat.cast_nonneg n) _
  -- Decompose the difference into three clean error terms:
  set I_z : ℝ := ∫ t in (0 : ℝ)..z, Real.exp (-(t ^ 2 / 2))
  have hdecomp :
      Real.sqrt (n : ℝ) *
          ((gaussianCDF s - 1 / 2 +
              1 / (Real.sqrt (2 * Real.pi) * Real.sqrt ((n : ℝ) * (p * (1 - p)))) *
                ((p - ((n : ℝ) * p - (k : ℝ))) * (1 - Real.exp (-s ^ 2 / 2)) +
                  (1 - 2 * p) / 3 * (2 - (s ^ 2 + 2) * Real.exp (-s ^ 2 / 2)))) -
            (1 / 2 - 1 / Real.sqrt (2 * Real.pi) * I_z)) -
          (2 - p) / (3 * (Real.sqrt (2 * Real.pi) * Real.sqrt (p * (1 - p)))) =
        -(Real.sqrt (n : ℝ) * (1 - gaussianCDF s)) -
          1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (p * (1 - p))) *
            ((p - θ) * Real.exp (-s ^ 2 / 2) +
              (1 - 2 * p) / 3 * (s ^ 2 + 2) * Real.exp (-s ^ 2 / 2)) +
          Real.sqrt (n : ℝ) / Real.sqrt (2 * Real.pi) * (I_z - z) := by
    have hz_def : z = θ / (Real.sqrt (n : ℝ) * Real.sqrt (p * (1 - p))) := by
      dsimp [z]; rw [hsqrt_prod]
    have hθ_def : (n : ℝ) * p - (k : ℝ) = θ := rfl
    rw [hθ_def, hsqrt_prod, hz_def]
    field_simp [h2pi_pos.ne', hσ_pos.ne', hn_sqrt_pos.ne']
    ring
  rw [hdecomp]
  -- Bound 1: Mills tail `Real.sqrt n * (1 - gaussianCDF s)`
  have hmills :
      |-(Real.sqrt (n : ℝ) * (1 - gaussianCDF s))| ≤
        1 / Real.sqrt (2 * Real.pi) * (s ^ 8 * Real.exp (-1 / 4 * s ^ 2)) := by
    have h1_nn : 0 ≤ 1 - gaussianCDF s := sub_nonneg.mpr measureReal_le_one
    rw [abs_neg, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) h1_nn), hsqrt_eq]
    have hm := one_sub_gaussianCDF_le_mills hs_pos
    rw [gaussianPDFReal_std_eq, gaussianPDFReal_zero_eq] at hm
    have hdiv_le :
        1 / Real.sqrt (2 * Real.pi) * Real.exp (-s ^ 2 / 2) / s ≤
          1 / Real.sqrt (2 * Real.pi) * Real.exp (-1 / 4 * s ^ 2) := by
      have hexp_le : Real.exp (-s ^ 2 / 2) ≤ Real.exp (-1 / 4 * s ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg s])
      calc
        1 / Real.sqrt (2 * Real.pi) * Real.exp (-s ^ 2 / 2) / s ≤
            1 / Real.sqrt (2 * Real.pi) * Real.exp (-s ^ 2 / 2) / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one hs1
        _ ≤ 1 / Real.sqrt (2 * Real.pi) * Real.exp (-1 / 4 * s ^ 2) := by
          rw [div_one]
          exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
    calc
      s ^ 8 * (1 - gaussianCDF s) ≤
          s ^ 8 * (1 / Real.sqrt (2 * Real.pi) * Real.exp (-1 / 4 * s ^ 2)) :=
        mul_le_mul_of_nonneg_left (hm.trans hdiv_le) (by positivity)
      _ = 1 / Real.sqrt (2 * Real.pi) * (s ^ 8 * Real.exp (-1 / 4 * s ^ 2)) := by ring
  -- Bound 2: Model cutoff remainder at `s`
  have hmod_tail :
      |1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (p * (1 - p))) *
          ((p - θ) * Real.exp (-s ^ 2 / 2) +
            (1 - 2 * p) / 3 * (s ^ 2 + 2) * Real.exp (-s ^ 2 / 2))| ≤
        4 / (Real.sqrt (2 * Real.pi) * Real.sqrt (p * (1 - p))) *
          (s ^ 8 * Real.exp (-1 / 4 * s ^ 2)) := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have hpθ : |p - θ| ≤ 1 := abs_le.mpr ⟨by linarith [hp.1, hθ_mem.2], by linarith [hp.2, hθ_mem.1]⟩
    have h12p : |(1 - 2 * p) / 3| ≤ 1 := abs_le.mpr ⟨by linarith [hp.2], by linarith [hp.1]⟩
    have hinner :
        |(p - θ) * Real.exp (-s ^ 2 / 2) +
            (1 - 2 * p) / 3 * (s ^ 2 + 2) * Real.exp (-s ^ 2 / 2)| ≤
          (s ^ 2 + 3) * Real.exp (-s ^ 2 / 2) := by
      have h1 : |(p - θ) * Real.exp (-s ^ 2 / 2)| ≤ 1 * Real.exp (-s ^ 2 / 2) := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right hpθ (Real.exp_pos _).le
      have h2 :
          |(1 - 2 * p) / 3 * (s ^ 2 + 2) * Real.exp (-s ^ 2 / 2)| ≤
            (s ^ 2 + 2) * Real.exp (-s ^ 2 / 2) := by
        have hs22 : 0 ≤ s ^ 2 + 2 := by positivity
        rw [mul_assoc, abs_mul, abs_mul, abs_of_nonneg hs22, abs_of_pos (Real.exp_pos _)]
        calc
          |(1 - 2 * p) / 3| * ((s ^ 2 + 2) * Real.exp (-s ^ 2 / 2)) ≤
              1 * ((s ^ 2 + 2) * Real.exp (-s ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_right h12p (by positivity)
          _ = (s ^ 2 + 2) * Real.exp (-s ^ 2 / 2) := one_mul _
      linarith [abs_add_le ((p - θ) * Real.exp (-s ^ 2 / 2))
        ((1 - 2 * p) / 3 * (s ^ 2 + 2) * Real.exp (-s ^ 2 / 2))]
    have hs2_3 : (s ^ 2 + 3) * Real.exp (-s ^ 2 / 2) ≤ 4 * (s ^ 8 * Real.exp (-1 / 4 * s ^ 2)) := by
      have hs2_le : s ^ 2 + 3 ≤ 4 * s ^ 8 := by
        have hs2_s8 : s ^ 2 ≤ s ^ 8 := pow_le_pow_right₀ hs1 (by norm_num)
        have h1_s8 : 1 ≤ s ^ 8 := one_le_pow₀ hs1
        linarith
      have hexp_le : Real.exp (-s ^ 2 / 2) ≤ Real.exp (-1 / 4 * s ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg s])
      calc
        (s ^ 2 + 3) * Real.exp (-s ^ 2 / 2) ≤ (4 * s ^ 8) * Real.exp (-1 / 4 * s ^ 2) :=
          mul_le_mul hs2_le hexp_le (Real.exp_pos _).le (by positivity)
        _ = 4 * (s ^ 8 * Real.exp (-1 / 4 * s ^ 2)) := by ring
    calc
      1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (p * (1 - p))) *
          |(p - θ) * Real.exp (-s ^ 2 / 2) +
            (1 - 2 * p) / 3 * (s ^ 2 + 2) * Real.exp (-s ^ 2 / 2)| ≤
        1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (p * (1 - p))) *
          (4 * (s ^ 8 * Real.exp (-1 / 4 * s ^ 2))) :=
        mul_le_mul_of_nonneg_left (hinner.trans hs2_3) (by positivity)
      _ = 4 / (Real.sqrt (2 * Real.pi) * Real.sqrt (p * (1 - p))) *
          (s ^ 8 * Real.exp (-1 / 4 * s ^ 2)) := by ring
  -- Bound 3: Cubic Gaussian Taylor remainder `|I_z - z| ≤ z^3 / 6`
  have hIz_bound :
      |Real.sqrt (n : ℝ) / Real.sqrt (2 * Real.pi) * (I_z - z)| ≤ Ccub * (1 / s ^ 16) := by
    have hlo := gaussHalfIntPoly_two_mul_le_integral 1 hz_nn
    have hhi := integral_le_gaussHalfIntPoly_two_mul_add_one 0 hz_nn
    have hp1 : gaussHalfIntPoly 1 z = z := by
      simp [gaussHalfIntPoly]
    have hp2 : gaussHalfIntPoly 2 z = z - z ^ 3 / 6 := by
      simp [gaussHalfIntPoly, Finset.sum_range_succ, Nat.factorial]
      ring
    rw [hp2] at hlo
    rw [hp1] at hhi
    have hIz_abs : |I_z - z| ≤ z ^ 3 / 6 := by
      dsimp [I_z]
      exact abs_le.mpr ⟨by linarith, by linarith [pow_nonneg hz_nn 3]⟩
    have hz_le : z ≤ 1 / (Real.sqrt (n : ℝ) * Real.sqrt (p * (1 - p))) := by
      dsimp [z]
      rw [hsqrt_prod]
      exact div_le_div_of_nonneg_right hθ_mem.2 (by positivity)
    have hz3_le : z ^ 3 ≤ 1 / (Real.sqrt (n : ℝ) ^ 3 * Real.sqrt (p * (1 - p)) ^ 3) := by
      calc
        z ^ 3 ≤ (1 / (Real.sqrt (n : ℝ) * Real.sqrt (p * (1 - p)))) ^ 3 :=
          pow_le_pow_left₀ hz_nn hz_le 3
        _ = 1 / (Real.sqrt (n : ℝ) ^ 3 * Real.sqrt (p * (1 - p)) ^ 3) := by
          rw [div_pow, mul_pow, one_pow]
    rw [abs_mul, abs_of_pos (by positivity)]
    calc
      Real.sqrt (n : ℝ) / Real.sqrt (2 * Real.pi) * |I_z - z| ≤
          Real.sqrt (n : ℝ) / Real.sqrt (2 * Real.pi) *
            (1 / (Real.sqrt (n : ℝ) ^ 3 * Real.sqrt (p * (1 - p)) ^ 3) / 6) :=
        mul_le_mul_of_nonneg_left
          (hIz_abs.trans (div_le_div_of_nonneg_right hz3_le (by norm_num))) (by positivity)
      _ = Ccub * (1 / s ^ 16) := by
        dsimp [Ccub]
        rw [hsqrt_eq]
        field_simp [h2pi_pos.ne', hσ_pos.ne', hs_pos.ne']
  rw [Real.norm_eq_abs]
  have htri :
      |-(Real.sqrt (n : ℝ) * (1 - gaussianCDF s)) -
          1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (p * (1 - p))) *
            ((p - θ) * Real.exp (-s ^ 2 / 2) +
              (1 - 2 * p) / 3 * (s ^ 2 + 2) * Real.exp (-s ^ 2 / 2)) +
          Real.sqrt (n : ℝ) / Real.sqrt (2 * Real.pi) * (I_z - z)| ≤
        |-(Real.sqrt (n : ℝ) * (1 - gaussianCDF s))| +
          |1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (p * (1 - p))) *
            ((p - θ) * Real.exp (-s ^ 2 / 2) +
              (1 - 2 * p) / 3 * (s ^ 2 + 2) * Real.exp (-s ^ 2 / 2))| +
          |Real.sqrt (n : ℝ) / Real.sqrt (2 * Real.pi) * (I_z - z)| := by
    set A := -(Real.sqrt (n : ℝ) * (1 - gaussianCDF s))
    set B := 1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (p * (1 - p))) *
      ((p - θ) * Real.exp (-s ^ 2 / 2) +
        (1 - 2 * p) / 3 * (s ^ 2 + 2) * Real.exp (-s ^ 2 / 2))
    set D := Real.sqrt (n : ℝ) / Real.sqrt (2 * Real.pi) * (I_z - z)
    linarith [abs_add_le (A - B) D, abs_sub A B]
  have hrhs_eq :
      1 / Real.sqrt (2 * Real.pi) * (s ^ 8 * Real.exp (-1 / 4 * s ^ 2)) +
          4 / (Real.sqrt (2 * Real.pi) * Real.sqrt (p * (1 - p))) *
            (s ^ 8 * Real.exp (-1 / 4 * s ^ 2)) +
          Ccub * (1 / s ^ 16) =
        Cexp * (s ^ 8 * Real.exp (-(1 / 4) * s ^ 2)) + Ccub * (1 / s ^ 16) := by
    dsimp [Cexp]
    have hexp_eq : Real.exp (-1 / 4 * s ^ 2) = Real.exp (-(1 / 4) * s ^ 2) := by
      congr 1; ring
    rw [hexp_eq]
    ring
  linarith [htri, hmills, hmod_tail, hIz_bound, hrhs_eq]

/-! ## 6. Combining the pieces: central binomial CDF asymptotic -/

/-- `√n * (binomialLaplaceIntegral p n ⌊n p⌋ - gaussianCDF (bernoulliSumAtom p n ⌊n p⌋))`
converges to `(2 - p) / (3 √(2 π p (1 - p)))`. -/
theorem tendsto_sqrt_mul_binomialLaplaceIntegral_sub_gaussianCDF
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto
      (fun n : ℕ =>
        Real.sqrt (n : ℝ) *
          (binomialLaplaceIntegral p n (Nat.floor ((n : ℝ) * p)) -
            gaussianCDF (bernoulliSumAtom p n (Nat.floor ((n : ℝ) * p)))))
      atTop
      (𝓝 ((2 - p) / (3 * Real.sqrt (2 * Real.pi * (p * (1 - p)))))) := by
  have htail := tendsto_sqrt_mul_binomialLaplaceTail_zero hp
  have hcen := tendsto_sqrt_mul_central_laplace_error_zero hp
  have hmod := tendsto_sqrt_mul_model_sub_gaussianCDF hp
  have hsum := (htail.add hcen).add hmod
  rw [zero_add, zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  unfold binomialLaplaceIntegral
  set k : ℕ := Nat.floor ((n : ℝ) * p)
  have hint1 : IntervalIntegrable (binomialLaplaceIntegrand p n k) volume 0 (fourthSqrt n) := by
    unfold binomialLaplaceIntegrand
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hint2 : IntervalIntegrable (binomialLaplaceIntegrand p n k) volume
      (fourthSqrt n) (binomialLaplaceUpper p n) := by
    unfold binomialLaplaceIntegrand
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  ring

/-- Normalized central floor threshold `bernoulliSumAtom p n ⌊n p⌋ → 0` as `n → ∞`. -/
theorem tendsto_bernoulliSumAtom_floor_zero {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => bernoulliSumAtom p n (Nat.floor ((n : ℝ) * p))) atTop (𝓝 0) := by
  have hp_pos : 0 < p := hp.1
  have hσ_pos : 0 < Real.sqrt (p * (1 - p)) := sqrt_mul_one_sub_pos_of_mem_Ioo hp
  have hzero :
      Tendsto (fun n : ℕ => 1 / Real.sqrt (p * (1 - p)) * (1 / fourthSqrt n) ^ 8)
        atTop (𝓝 0) := by
    have h := (tendsto_inv_fourthSqrt_zero.pow 8).const_mul (1 / Real.sqrt (p * (1 - p)))
    rwa [zero_pow (by norm_num : 8 ≠ 0), mul_zero] at h
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : 0 < n := by omega
  have hnR_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_sqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR_pos
  have hs_pos : 0 < fourthSqrt n := fourthSqrt_pos hn_pos
  set k : ℕ := Nat.floor ((n : ℝ) * p)
  have hk_le : (k : ℝ) ≤ (n : ℝ) * p := Nat.floor_le (by positivity)
  have hlt_k1 : (n : ℝ) * p < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have habs_num : |(k : ℝ) - (n : ℝ) * p| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  unfold bernoulliSumAtom
  rw [Real.norm_eq_abs, Real.sqrt_mul (Nat.cast_nonneg n), abs_div,
    abs_of_pos (mul_pos hn_sqrt_pos hσ_pos), ← fourthSqrt_pow_eight]
  calc
    |(k : ℝ) - (n : ℝ) * p| / (fourthSqrt n ^ 8 * Real.sqrt (p * (1 - p))) ≤
        1 / (fourthSqrt n ^ 8 * Real.sqrt (p * (1 - p))) :=
      div_le_div_of_nonneg_right habs_num (by positivity)
    _ = 1 / Real.sqrt (p * (1 - p)) * (1 / fourthSqrt n) ^ 8 := by
      rw [div_pow, one_pow]
      field_simp [hσ_pos.ne', hs_pos.ne']

/-- `binomialLaplaceIntegral p n ⌊n p⌋ → 1 / 2` as `n → ∞`. -/
theorem tendsto_binomialLaplaceIntegral_half {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => binomialLaplaceIntegral p n (Nat.floor ((n : ℝ) * p)))
      atTop (𝓝 (1 / 2)) := by
  have hscaled := tendsto_sqrt_mul_binomialLaplaceIntegral_sub_gaussianCDF hp
  have hinv_sqrt : Tendsto (fun n : ℕ => 1 / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    have h8 := tendsto_inv_fourthSqrt_zero.pow 8
    rw [zero_pow (by norm_num : 8 ≠ 0)] at h8
    refine h8.congr fun n => ?_
    rw [div_pow, one_pow, fourthSqrt_pow_eight]
  have hdiff_zero :
      Tendsto
        (fun n : ℕ =>
          binomialLaplaceIntegral p n (Nat.floor ((n : ℝ) * p)) -
            gaussianCDF (bernoulliSumAtom p n (Nat.floor ((n : ℝ) * p))))
        atTop (𝓝 0) := by
    have hprod := hinv_sqrt.mul hscaled
    rw [ zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_sqrt_ne : Real.sqrt (n : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
    field_simp [hn_sqrt_ne]
  have hcdf_lim :
      Tendsto (fun n : ℕ => gaussianCDF (bernoulliSumAtom p n (Nat.floor ((n : ℝ) * p))))
        atTop (𝓝 (1 / 2)) := by
    rw [← gaussianCDF_zero_eq_half]
    exact (hasDerivAt_gaussianCDF 0).continuousAt.tendsto.comp
      (tendsto_bernoulliSumAtom_floor_zero hp)
  simpa using hdiff_zero.add hcdf_lim

/-- **Central binomial CDF asymptotic (`Proposition j:external:limit`):**
For any `p ∈ (0, 1)` and `k_n = ⌊n p⌋`,
`√n * (∑_{j ≤ k_n} C(n, j) p^j (1 - p)^(n - j) - Φ((k_n - n p) / √(n p (1 - p))))`
converges to `(2 - p) / (3 √(2 π p (1 - p)))` as `n → ∞`. -/
theorem tendsto_sqrt_mul_binomialCDF_sub_gaussianCDF
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto
      (fun n : ℕ =>
        Real.sqrt (n : ℝ) *
          ((∑ j ∈ Finset.range (Nat.floor ((n : ℝ) * p) + 1), bernoulliSumMass p n j) -
            gaussianCDF (bernoulliSumAtom p n (Nat.floor ((n : ℝ) * p)))))
      atTop
      (𝓝 ((2 - p) / (3 * Real.sqrt (2 * Real.pi * (p * (1 - p)))))) := by
  have hA := tendsto_sqrt_mul_binomialBetaPrefactor_sub_one hp
  have hJ_half := tendsto_binomialLaplaceIntegral_half hp
  have hJ_diff := tendsto_sqrt_mul_binomialLaplaceIntegral_sub_gaussianCDF hp
  have hcomb := (hA.mul hJ_half).add hJ_diff
  rw [zero_mul, zero_add] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : 0 < n := by omega
  have hnR_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hk_lt_n : Nat.floor ((n : ℝ) * p) < n := by
    have hk_le : (Nat.floor ((n : ℝ) * p) : ℝ) ≤ (n : ℝ) * p :=
      Nat.floor_le (mul_nonneg hnR_pos.le hp.1.le)
    exact (Nat.cast_lt (α := ℝ)).mp (by nlinarith [hp.2, hnR_pos, hk_le])
  rw [sum_bernoulliSumMass_eq_prefactor_mul_laplace hp hk_lt_n]
  ring

end BerryEsseen
