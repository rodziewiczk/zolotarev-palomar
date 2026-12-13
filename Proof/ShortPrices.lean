module

public import Proof.SmallComparison

@[expose] public section

/-! A price table checks a list of scale choices at once. The same
intervals and the same running derivative bound serve every choice. -/

noncomputable section
namespace Zolotarev.Short
open MeasureTheory Set Real BerryEsseen Match Phase Frequency Bridge
open Seven.Comparison Seven.FP Seven.Tariff

structure Rule where
  pct : ℕ
  cap : ℕ
  cash : ℕ

def margin (rs : List Rule) (l a g v : ℕ) :=
  decide (a ≤ g) && rs.all fun r => decide
    (l < r.cap → 100*v + r.pct*g ≤ r.cash)

def Quotes (d : ℕ) (rs : List Rule) (D z : ℝ) :=
  ∀ r ∈ rs, D ≤ val r.cap → 2 < val r.cap →
    V d D false + (r.pct:ℝ)/100*G d z ≤ (r.cash:ℝ)/(100*Seven.FP.M)

abbrev Prefix (d : ℕ) (rs : List Rule) := Track d (Quotes d rs)
def Prices (d : ℕ) (rs : List Rule) :=
  ∀ D ∈ Icc (2:ℝ) 3.13, ∀ z ∈ Icc (2:ℝ) D, Quotes d rs D z

variable {a g v w l r N d : ℕ} {D z : ℝ} {rs : List Rule}

lemma quote (hm : margin rs l a g v = true) (hp : Pointwise d D l g v w)
    (hl : val l < D ∨ val l = 2) (hg : G d z ≤ val g) : Quotes d rs D z := by
  rw [margin,Bool.and_eq_true,List.all_eq_true] at hm
  intro t ht hd hc
  have hh := of_decide_eq_true (hm.2 t ht)
  exact use_money hg hp.basic (hh (scale_lt hl hc rfl hd))

theorem first_row (ht : checkedAt d 20000000000 r N g v w = true)
    (hm : margin rs 20000000000 0 g v = true) : Prefix d rs r g :=
  start_track ht (quote hm)

theorem append_row (h : Prefix d rs l a) (ht : checkedAt d l r N g v w = true)
    (hm : margin rs l a g v = true) : Prefix d rs r g := by
  have he := hm
  rw [margin,Bool.and_eq_true] at he
  exact h.extend ht (of_decide_eq_true he.1) (quote hm)

theorem finish (h : Prefix d rs 31300000000 g) : Prices d rs := by
  have he : val 31300000000 = 3.13 := by norm_num [val,Seven.FP.M]
  have hh := h.quotes
  rw [he] at hh
  exact hh

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {H c fee lam b : ℝ}

lemma at_rule (hm : Standard μ) (ha : Small.Above d c μ H)
    (h : Prices d rs) {t : Rule} (ht : t ∈ rs)
    (hv : Valid μ lam) (hz : zone μ (costScale μ lam) false)
    (hd : costScale μ lam ≤ b) (hb : b ∈ Ioc (2:ℝ) 3.13)
    (hcap : val t.cap = b) (hlam : (t.pct:ℝ)/100 = lam)
    (hcost : (t.cash:ℝ)/(100*Seven.FP.M) = c-fee) :
    fee*excess μ ≤ Small.room d c μ H := by
  have he : ∀ D ∈ Icc 2 (costScale μ lam), ∀ z ∈ Icc 2 D,
      V d D false + lam*G d z ≤ c-fee := by
    intro D hD z hZ
    rw [← hlam,← hcost]
    exact h D ⟨hD.1,hD.2.trans (hd.trans hb.2)⟩ z hZ t ht
      (hcap ▸ hD.2.trans hd) (hcap ▸ hb.1)
  have hh := priced_at d hm H hv le_rfl hz he
  have hmaj := Fourier.majorization hm (sampleSize d) H (scale_pos hm hv.lam_nn)
  unfold sampleIntegral at hh
  unfold Small.Above at ha
  unfold Small.room
  unfold excess at hh ⊢
  linarith only [hh,ha,mul_le_mul_of_nonneg_left hmaj (sqrt_nonneg (sampleSize d:ℝ))]

end Zolotarev.Short
