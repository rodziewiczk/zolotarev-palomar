module

public import Proof.Zolotarev.Chain
public import Proof.Zolotarev.BellTelescope

@[expose] public section

/-!
Ordinary and mixed columns at the independently rounded reference.
A single counting lemma covers both variance and third-order costs.
-/

noncomputable section
namespace Zolotarev.Cut

open Real Set MeasureTheory ProbabilityTheory

variable {F : ℝ → ℝ} {r v m u R S : ℝ} {Ω : Type*}
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a b : Ω → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

variable {n : ℕ} {U : Columns n Ω} {s₀ s₁ η γ t : ℝ} {k : ℕ}
  {ν₀ ν₁ : Measure ℝ} [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]

variable {c₀ c₁ p : ℝ}

def picked (U : Columns n Ω) (k : ℕ) (i : Fin n) (ω : Ω) := pick k i (U i ω)

def choose {α : Type*} (k : ℕ) (x y : α) (i : Fin n) := if i.val < k then y else x

instance choose_prob (k : ℕ) (ν₀ ν₁ : Measure ℝ) [IsProbabilityMeasure ν₀]
    [IsProbabilityMeasure ν₁] (i : Fin n) : IsProbabilityMeasure (choose k ν₀ ν₁ i) := by
  unfold choose
  split <;> infer_instance

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁] in
lemma picked_chain (h : Hyp μ U s₀ s₁) (h₀ : Price ν₀ c₀) (h₁ : Price ν₁ c₁)
    (hl : ∀ i, MeasurePreserving (fun ω => (U i ω).1) μ ν₀)
    (hu : ∀ i, MeasurePreserving (fun ω => (U i ω).2) μ ν₁) (k : ℕ) :
    Chain μ (picked U k) (choose k ν₀ ν₁) (choose k c₀ c₁) := by
  refine ⟨h.indep.comp (pick k) (measurable_pick k),?_,?_⟩
  · intro i
    change MeasurePreserving (fun ω => pick k i (U i ω)) μ _
    by_cases hi : i.val < k
    · simpa only [pick,choose,ite_eq_left hi] using (hu i)
    · simpa only [pick,choose,ite_eq_right hi] using (hl i)
  · intro i
    by_cases hi : i.val < k
    · simpa only [choose,ite_eq_left hi] using h₁
    · simpa only [choose,ite_eq_right hi] using h₀

lemma count_choose (x y : ℝ) (i : Fin n) :
    ∑ j ∈ Finset.univ.erase i, choose i.val x y j = (n:ℝ)*x+i.val*(y-x)-x := by
  have he (j : Fin n) : choose i.val x y j = x + fixed i.val j*(y-x) := by
    unfold choose fixed
    split <;> ring
  have hh : ∑ j : Fin n, fixed i.val j = (i.val:ℝ) := by
    simpa using (fixed_telescope i.isLt.le (fun j => (j:ℝ))).symm
  have hg := Finset.add_sum_erase Finset.univ (choose i.val x y) (Finset.mem_univ i)
  rw [show (∑ j : Fin n, choose i.val x y j) =
      (∑ j : Fin n, (x+fixed i.val j*(y-x))) from Finset.sum_congr rfl (fun j _ => he j),
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.sum_mul,hh,show choose i.val x y i=x by simp [choose]] at hg
  linarith

lemma count_reference {α β : Type*} (x y : α) (a b : β) (f : α → β → ℝ)
    (i : Fin n) (hp : (i.val:ℝ)+γ=n*p) :
    avg γ (f x a) (f y b) +
      (∑ j ∈ Finset.univ.erase i, f (choose i.val x y j) (choose i.val a b j)) =
      n*avg p (f x a) (f y b) := by
  have he (j : Fin n) :
      f (choose i.val x y j) (choose i.val a b j) = choose i.val (f x a) (f y b) j := by
    unfold choose
    split <;> rfl
  simp_rw [he]
  rw [count_choose]
  unfold avg
  linear_combination (f y b-f x a)*hp

end Zolotarev.Cut
