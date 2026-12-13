module

public import Proof.SevenGPrice

@[expose] public section

/-!
Generic integral bounds on the half grid and the specialization to
the two price functions. The upper endpoint uses a separate charge.
-/

noncomputable section
namespace Zolotarev.Seven.Tariff

open MeasureTheory Set Real BerryEsseen Comparison Frequency FP
variable {s x D : ℝ}
variable {i j l r : ℕ}

lemma sum_tiles {F : ℝ → ℝ} {w : ℕ → ℕ} {n N : ℕ} (hn : 0 < N) (hf : IntegrableOn F (Ioc 0 ((n:ℝ)/N)))
    (hu : ∀ i : ℕ, i < n → ∀ s ∈ Ioo ((i:ℝ)/N) (((i+1:ℕ):ℝ)/N), F s ≤ val (w i))
    (hi : i ≤ n) :
    (∫ s in Ioc 0 ((i:ℝ)/N), F s) ≤ val (addTiles w i) / N := by
  induction i with
  | zero => simp [addTiles,val]
  | succ i ih =>
    let a : ℝ := i / (N:ℝ)
    let d : ℝ := ((i+1:ℕ):ℝ) / N
    have hn' : 0 < (N:ℝ) := by positivity
    have ha : 0 ≤ a := by unfold a; positivity
    have hd : d ≤ (n:ℝ)/N := by unfold d; gcongr
    have had : a ≤ d := by unfold a d; gcongr; omega
    have h₁ := hf.mono_set (Ioc_subset_Ioc le_rfl (had.trans hd))
    have h₂ := hf.mono_set (Ioc_subset_Ioc ha hd)
    have hh : Disjoint (Ioc (0:ℝ) a) (Ioc a d) :=
      Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_right _ _))
    have hstep : (∫ s in Ioc a d, F s) ≤ val (w i)/N := by
      rw [integral_Ioc_eq_integral_Ioo]
      have hfi := h₂.mono_set Ioo_subset_Ioc_self
      have hci : IntegrableOn (fun _ : ℝ => val (w i)) (Ioo a d) :=
        integrableOn_const (by simp)
      apply (setIntegral_mono_on hfi hci measurableSet_Ioo (hu i hi)).trans
      rw [setIntegral_const,Real.volume_real_Ioo,max_eq_left (sub_nonneg.mpr had),smul_eq_mul]
      unfold d a
      push_cast
      exact le_of_eq (by ring)
    change (∫ s in Ioc 0 d, F s) ≤ val (addTiles w i + w i) / N
    rw [← Ioc_union_Ioc_eq_Ioc ha had,setIntegral_union hh measurableSet_Ioc h₁ h₂,
      val_add,add_div]
    exact add_le_add (ih (by omega)) hstep


variable {N k : ℕ}

variable (d : ℕ)

def density (D : ℝ) (mode : Option Bool) :=
  match mode with
  | none => body d D
  | some t => vDensity d D t

lemma density_int (hd : 2 ≤ D) (mode : Option Bool) :
    IntegrableOn (density d D mode) half := by
  cases mode
  · exact body_int d hd
  · exact v_int d _ _

lemma tile_bound (hd : 2 ≤ D) (hl : Dn D l) (hr : Up D r) (hl' : 0 < l)
    (mode : Option Bool) (hn : 0 < N) (hg : N%25 = 0) (hk : k < N)
    (hs : s ∈ Ioo ((k:ℝ)/(↑(2*N:ℕ):ℝ)) (((k+1:ℕ):ℝ)/(↑(2*N:ℕ):ℝ))) :
    density d D mode s ≤ val (tile d l r N mode k) := by
  have hn' : 0 < (↑(2*N:ℕ):ℝ) := by positivity
  have hi : Dn s (k*M/(2*N)) := by
    apply le_trans _ hs.1.le
    have hh := cast_dn (k*M) (2*N)
    rw [Nat.cast_mul,Nat.cast_mul (m := k)] at hh
    unfold val
    have hm := mp
    field_simp
    linarith
  have hj : Up s ((k+1)*M/(2*N)+1) := by
    refine ⟨le_trans (by positivity) hs.1.le,hs.2.le.trans ?_⟩
    have hh := cast_up ((k+1)*M) (show 0<2*N by omega)
    rw [Nat.cast_mul,Nat.cast_mul (m := (k+1)*M/(2*N)+1),Nat.cast_add (m := (k+1)*M/(2*N)),Nat.cast_one] at hh
    unfold val
    have hm := mp
    rw [Nat.cast_add (m := (k+1)*M/(2*N)),Nat.cast_one]
    field_simp
    linarith
  have hu : s ∈ half := by
    refine ⟨lt_of_le_of_lt (by positivity) hs.1,hs.2.trans_le ?_⟩
    rw [div_le_iff₀ hn',Nat.cast_mul,Nat.cast_ofNat]
    linarith [show ((k+1:ℕ):ℝ) ≤ N by exact_mod_cast hk]
  cases mode
  next =>
    apply (g_price d hu hi hj hd hl hr hl' (line := decide (25*(k+1) ≤ 18*N)) ?_).2
    rw [decide_eq_true_iff]
    obtain ⟨ha,hb⟩ := hs
    rw [div_lt_iff₀ hn',Nat.cast_mul,Nat.cast_ofNat] at ha
    rw [lt_div_iff₀ hn',Nat.cast_mul,Nat.cast_ofNat] at hb
    constructor
    · intro hw
      have hh : (25:ℝ)*(↑(k+1:ℕ):ℝ) ≤ 18*N := by exact_mod_cast hw
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < N by positivity)
      linarith
    · intro hw
      by_contra ht
      have hh : 18*N ≤ 25*k := by omega
      have ha' : (18:ℝ)*N ≤ 25*k := by exact_mod_cast hh
      linarith only [ha,ha',mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α := ℝ) N)]
  next t => exact (v_price d hu hi hj hd hl hr hl' t).2

end Zolotarev.Seven.Tariff
