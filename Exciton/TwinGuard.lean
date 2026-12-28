module

public import Exciton.TwinChange

/-! Construct the analytic comparison using a form bound and a source that vanishes on the required sector. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Ribbon

open Embed Cold Virtual Magnet Circuit Thermal Cascade
open scoped ComplexOrder MatrixOrder ComplexConjugate
open Filter Topology
variable {I : Type} [Fintype I] [DecidableEq I]
    {A B C H S : Mat I} {k n m : ℕ} {b c u v τ : ℝ}
variable {D X Y P R : Mat I} {t r a : ℝ}


theorem project_heat (hx : Commute X P) (hh : H * P = 0) (s : ℝ) :
    exp (s • (X+H)) * P = exp (s • X) * P := by
  have he : Through P (X+H) X := by rw [Through,Matrix.add_mul,hh,add_zero,hx.eq]
  rw [(he.real s).exp,((hx.smul_left s).exp_left).eq]

theorem affine_path (hx : Commute X P) (hy : Commute Y P) (hh : H * P = 0)
    (hs : Commute S P) (ht : t ≠ 0) (hr : (r+r)*‖S‖ ≤ 1)
    (hd : Guard (actBy (t • S) X - Y) (|t| • C)) (hc : 0 ≤ C)
    (hb : ∀ M : Mat I, M.IsHermitian → M ≤ symmPart (Y+H) + (r+r) • C →
      (exp M).trace.re ≤ b) : Connects X Y P t r b := by
  let D := t⁻¹ • (actBy (t • S) X - Y)
  let G := fun z : ℂ => Y + H + z • D
  let L := fun z : ℂ => -(z • S)
  have hg : Guard D C := by
    have h₀ := hd.scale t⁻¹
    rwa [abs_inv,smul_smul,inv_mul_cancel₀ (abs_ne_zero.mpr ht),one_smul] at h₀
  refine ⟨⟨G,L,by unfold G; fun_prop,
    by unfold L; fun_prop,?_,?_,?_⟩⟩
  · intro s
    simpa [changeHeat,G,L,actBy] using project_heat hy hh s
  · intro s
    have he : G t = actBy (t • S) X + H := by
      unfold G D
      rw [Complex.coe_smul,smul_smul,mul_inv_cancel₀ ht,one_smul]
      abel
    have hh' : actBy (-(t • S)) H * P = 0 := by
      rw [actBy,Matrix.mul_assoc,neg_neg,((hs.smul_left t).exp_left).eq,← Matrix.mul_assoc,
        Matrix.mul_assoc _ H P,hh,Matrix.mul_zero,Matrix.zero_mul]
    rw [changeHeat,show L t = -(t • S) by unfold L; rw [Complex.coe_smul],act_exp,act_real,he,
      act_add,act_back,project_heat hx hh']
  intro z hz
  refine ⟨hb _ (by simp [IsHermitian,symmPart,add_comm]) ?_,?_⟩
  · unfold G
    rw [symm_add]
    apply add_le_add le_rfl
    by_cases h : z = 0
    · subst z
      rw [zero_smul,show symmPart (0 : Mat I) = 0 by simp [symmPart]]
      exact smul_nonneg ((norm_nonneg _).trans hz) hc
    have he := hg (z / ↑‖z‖) (by simp; exact div_self_le_one _)
    have hi := smul_le_smul_of_nonneg_left he (norm_nonneg z)
    rw [← symm_real,← Complex.coe_smul,smul_smul,mul_div_cancel₀ _ (by simp [h])] at hi
    exact hi.trans (smul_le_smul_of_nonneg_right hz hc)
  unfold L
  rw [norm_neg,norm_smul]
  exact (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans hr

end Ribbon

end Exciton
