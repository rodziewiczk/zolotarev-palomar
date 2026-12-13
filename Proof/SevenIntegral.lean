module

public import Proof.SevenSlot

@[expose] public section

/-!
Summing the uniform panel bounds, with the Prawitz split handled
as a piecewise integrable function.
-/

noncomputable section
namespace Zolotarev.Seven.Grid

open MeasureTheory Set Real Smoothing Frequency FP

variable {k l r x y : ℕ} {b s : ℝ}

variable {i N : ℕ} {L H F : ℝ → ℝ}

lemma join (hL : IntegrableOn L (Ioc 0 τ)) (hH : IntegrableOn H (Ioc τ 1)) :
    IntegrableOn (piece L H) (Ioc 0 1) ∧
    (∫ s in Ioc 0 1, piece L H s) =
      (∫ s in Ioc 0 τ, L s) + (∫ s in Ioc τ 1, H s) := by
  have he : EqOn (piece L H) L (Ioc 0 τ) := fun _ h => ite_eq_left h.2
  have hf : EqOn (piece L H) H (Ioc τ 1) := fun _ h => ite_eq_right (not_le.mpr h.1)
  have hi := hL.congr_fun he.symm measurableSet_Ioc
  have hj := hH.congr_fun hf.symm measurableSet_Ioc
  have hd : Disjoint (Ioc (0:ℝ) τ) (Ioc τ 1) :=
    Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_right _ _))
  rw [← Ioc_union_Ioc_eq_Ioc split_mem.1.le split_mem.2]
  exact ⟨integrableOn_union.mpr ⟨hi,hj⟩,by
    rw [setIntegral_union hd measurableSet_Ioc hi hj,setIntegral_congr_fun measurableSet_Ioc he,
      setIntegral_congr_fun measurableSet_Ioc hf]⟩

lemma sum_rule {f g : ℕ → ℕ} (h0 : g 0 = 0) (hg : ∀ i, g (i+1) = g i + f i)
    (hn : 0 < N) (hf : IntegrableOn F (Ioc 0 1))
    (hu : ∀ i : ℕ, i < N → ∀ s ∈ Ioo ((i:ℝ)/N) (((i+1:ℕ):ℝ)/N), F s ≤ val (f i))
    (hi : i ≤ N) :
    (∫ s in Ioc 0 ((i:ℝ)/N), F s) ≤ val (g i) / N := by
  induction i with
  | zero => simp [h0,val]
  | succ i ih =>
    let a : ℝ := i / (N:ℝ)
    let d : ℝ := ((i+1:ℕ):ℝ) / N
    have hn' : 0 < (N:ℝ) := by positivity
    have ha : 0 ≤ a := by unfold a; positivity
    have hd : d ≤ 1 := (div_le_iff₀ hn').mpr (by rw [one_mul]; exact_mod_cast hi)
    have had : a ≤ d := by unfold a d; gcongr; omega
    have h₁ := hf.mono_set (Ioc_subset_Ioc le_rfl (had.trans hd))
    have h₂ := hf.mono_set (Ioc_subset_Ioc ha hd)
    have hh : Disjoint (Ioc (0:ℝ) a) (Ioc a d) :=
      Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_right _ _))
    have hstep : (∫ s in Ioc a d, F s) ≤ val (f i)/N := by
      rw [integral_Ioc_eq_integral_Ioo]
      have hfi := h₂.mono_set Ioo_subset_Ioc_self
      have hci : IntegrableOn (fun _ : ℝ => val (f i)) (Ioo a d) :=
        integrableOn_const (by simp)
      apply (setIntegral_mono_on hfi hci measurableSet_Ioo (hu i hi)).trans
      rw [setIntegral_const,Real.volume_real_Ioo,max_eq_left (sub_nonneg.mpr had),smul_eq_mul]
      unfold d a
      push_cast
      exact le_of_eq (by ring)
    rw [hg]
    change (∫ s in Ioc 0 d, F s) ≤ val (g i + f i) / N
    rw [← Ioc_union_Ioc_eq_Ioc ha had,setIntegral_union hh measurableSet_Ioc h₁ h₂,
      val_add,add_div]
    exact add_le_add (ih (by omega)) hstep

lemma sum_panels (hn : 0 < N) (hf : IntegrableOn F (Ioc 0 1))
    (hu : ∀ i : ℕ, i < N → ∀ s ∈ Ioo ((i:ℝ)/N) (((i+1:ℕ):ℝ)/N), F s ≤ val (panel k l r N i))
    (hi : i ≤ N) :
    (∫ s in Ioc 0 ((i:ℝ)/N), F s) ≤ val (total k l r N i) / N := by
  exact sum_rule (g := total k l r N) rfl (fun _ => rfl) hn hf hu hi

variable {w c : ℕ}

lemma charge (hs : √k ≤ (w:ℝ)/100000) (hn : 0 < N) (hl : Dn b l)
    (ht : w * (total k l r N N + N * last k l r) ≤ c * N * l) :
    √k*(val (total k l r N N)/N + val (last k l r)) ≤ ((c:ℝ)/100000)*b := by
  have hm := mp
  have hn' : 0 < (N:ℝ) := by positivity
  apply (mul_le_mul_of_nonneg_right hs (add_nonneg
    (div_nonneg (nn _) hn'.le) (nn _))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (by positivity))
  have he : (w:ℝ) * ((total k l r N N:ℝ) + N * (last k l r:ℝ)) ≤ (c:ℝ) * N * l :=
    by exact_mod_cast ht
  unfold val
  field_simp
  linarith

theorem check_at_sound (hs : √k ≤ (w:ℝ)/100000)
    (hc : checkAt k w c l r N = true) (hl : Dn b l) (hr : Up b r) :
    Quadrature k ((c:ℝ)/100000) b := by
  rw [checkAt,decide_eq_true_iff] at hc
  obtain ⟨ha,hn,hg,ht⟩ := hc
  intro L H hL hH h₁ h₂
  obtain ⟨hf,he⟩ := join hL hH
  have hi := sum_panels hn hf (fun _ hi _ hx => slot hl hr hn hg hi h₁ h₂ hx) (le_refl N)
  rw [div_self (by positivity : (N:ℝ) ≠ 0),he] at hi
  exact le_trans (mul_le_mul_of_nonneg_left (add_le_add hi (tail_le hl hr ha))
    (sqrt_nonneg _)) (charge hs hn hl ht)

theorem check_sound (hc : check l r N = true) (hl : Dn b l) (hr : Up b r) :
    Quadrature 7 lowConstant b := by
  have hs : √(↑(7:ℕ):ℝ) ≤ (↑(264600:ℕ):ℝ)/100000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  simpa only [Nat.cast_ofNat,lowConstant] using check_at_sound hs
    (c := 40144) hc hl hr

end Zolotarev.Seven.Grid
