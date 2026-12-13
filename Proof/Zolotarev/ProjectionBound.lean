module

public import Proof.Zolotarev.NormalProjection

@[expose] public section

/-!
A form using only the two coefficients and a bound on the squared norm.
A supplied upper bound on the orthogonal residual may also be used.
-/

noncomputable section
namespace Zolotarev.NormalProjection

open Real
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e₀ e₁ f g : E} {A B T h S R : ℝ}

def residual (f e₀ e₁ : E) (A B : ℝ) := f-(A • e₀+B • e₁)

lemma residual_frame (he : Frame e₀ e₁) (ha : ⟪f,e₀⟫=A) (hb : ⟪f,e₁⟫=B) :
    ⟪residual f e₀ e₁ A B,e₀⟫ = 0 ∧ ⟪residual f e₀ e₁ A B,e₁⟫ = 0 ∧
    ‖residual f e₀ e₁ A B‖^2 = ‖f‖^2-A^2-B^2 := by
  have hc : ⟪e₁,e₀⟫ = 0 := (real_inner_comm _ _).trans he.cross
  unfold residual
  simp only [inner_sub_left,inner_add_left,real_inner_smul_left,ha,hb,
    hc,he.cross,real_inner_self_eq_norm_sq,he.first,he.second]
  refine ⟨by ring,by ring,?_⟩
  rw [norm_sub_sq_real,norm_add_sq_real,inner_add_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,
    he.cross,ha,hb,norm_smul,norm_smul,he.first,he.second]
  simp only [Real.norm_eq_abs,mul_one,sq_abs]
  ring

theorem projected_bound (he : Frame e₀ e₁) (hg : Normal e₀ e₁ g h)
    (ha : ⟪f,e₀⟫=A) (hb : ⟪f,e₁⟫=B)
    (hR : 0 ≤ R) (hf : 2*(‖f‖^2-A^2-B^2) ≤ R^2) (hT : R ≤ T)
    (hL : 0 ≤ ⟪f,g⟫-T) :
    ⟪f,g⟫-T ≤ A-T+B*h-(T-R)*h^2/2 := by
  obtain ⟨h₀,h₁,hn⟩ := residual_frame he ha hb
  have hr : √2*‖residual f e₀ e₁ A B‖ ≤ R := by
    apply le_of_sq_le_sq _ hR
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),hn]
    exact hf
  have hd : f = A • e₀+B • e₁+residual f e₀ e₁ A B := by rw [residual,add_sub_cancel]
  exact (envelope he hg hd h₀ h₁ (hr.trans hT) hL).trans
    (sub_le_sub_left (by gcongr) _)

theorem projected_exact (he : Frame e₀ e₁) (hg : Normal e₀ e₁ g h)
    (ha : ⟪f,e₀⟫=A) (hb : ⟪f,e₁⟫=B)
    (hT : √(2*(‖f‖^2-A^2-B^2)) ≤ T) (hL : 0 ≤ ⟪f,g⟫-T) :
    ⟪f,g⟫-T ≤ A-T+B*h-(T-√(2*(‖f‖^2-A^2-B^2)))*h^2/2 := by
  apply projected_bound he hg ha hb (sqrt_nonneg _) _ hT hL
  rw [Real.sq_sqrt']
  exact le_max_left _ _

end Zolotarev.NormalProjection
