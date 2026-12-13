module

public import Proof.TailPrice

@[expose] public section

/-! Gluing signed majorants, without measurability assumptions on the
function being bounded. -/
noncomputable section
namespace Zolotarev.Projection
open Real Set MeasureTheory
variable {f g : ℝ → ℝ} {a b c L M : ℝ} {s t : Set ℝ}

def Cover (f : ℝ → ℝ) (s : Set ℝ) (L : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, Integrable g ∧ (∀ x ∉ s, g x = 0) ∧ (∀ x ∈ s, f x ≤ g x) ∧
    (∫ x, g x) ≤ L

lemma cover_of (hs : MeasurableSet s) (hg : IntegrableOn g s)
    (hh : ∀ x ∈ s, f x ≤ g x) (hi : (∫ x in s, g x) ≤ L) : Cover f s L := by
  refine ⟨s.indicator g,hg.integrable_indicator hs,fun x h => indicator_of_notMem h _,
    fun x h => ?_,?_⟩
  · rw [indicator_of_mem h];exact hh x h
  · rwa [integral_indicator hs]

lemma cover_const (hab : a ≤ b) (h : ∀ x ∈ Ioc a b, f x ≤ c) :
    Cover f (Ioc a b) ((b-a)*c) := by
  apply cover_of (g := fun _ => c) measurableSet_Ioc (integrableOn_const (by simp)) h
  rw [setIntegral_const,Real.volume_real_Ioc_of_le hab,smul_eq_mul]

lemma Cover.increase (h : Cover f s L) (hl : L ≤ M) : Cover f s M := by
  obtain ⟨g,i,z,e,r⟩ := h
  exact ⟨g,i,z,e,r.trans hl⟩

lemma Cover.add (h : Cover f s L) (k : Cover f t M) (hd : Disjoint s t) :
    Cover f (s ∪ t) (L+M) := by
  obtain ⟨g,i,z,e,r⟩ := h
  obtain ⟨j,l,w,u,v⟩ := k
  refine ⟨fun x => g x+j x,i.add l,?_,?_,?_⟩
  · intro x hx
    dsimp only
    rw [z x (fun h => hx (.inl h)),w x (fun h => hx (.inr h)),add_zero]
  · intro x hx
    dsimp only
    rcases hx with h|h
    · rw [w x (fun ht => disjoint_left.mp hd h ht),add_zero]
      exact e x h
    · rw [z x (fun hs => disjoint_left.mp hd hs h),zero_add]
      exact u x h
  · rw [integral_add i l]
    exact add_le_add r v

lemma Cover.append (h : Cover f (Ioc a b) L) (k : Cover f (Ioc b c) M)
    (hab : a ≤ b) (hbc : b ≤ c) : Cover f (Ioc a c) (L+M) := by
  rw [← Ioc_union_Ioc_eq_Ioc hab hbc]
  exact h.add k (disjoint_left.mpr fun _ hl hr => hr.1.not_ge hl.2)

lemma Cover.finish (h : Cover f (Ioc a b) L) (k : Cover f (Ioi b) M)
    (hab : a ≤ b) : Cover f (Ioi a) (L+M) := by
  rw [← Ioc_union_Ioi_eq_Ioi hab]
  exact h.add k (disjoint_left.mpr fun _ hl hr => (mem_Ioi.mp hr).not_ge hl.2)

end Zolotarev.Projection
