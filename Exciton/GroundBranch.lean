module

public import Exciton.UnitState
public import Exciton.GraphCooling

/-! A local branch of eigenvectors, normalized by overlap with the initial state. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace EdgeLimit

open Cold Magnet Filter Topology
open scoped ComplexOrder ComplexConjugate ContDiff
variable {I : Type} [Fintype I] [DecidableEq I] {v w : I → ℂ}
    {D B : Mat I} {c t : ℝ} {L : ℝ → Mat I} {e : ℝ → ℝ}

def brace (D : Mat I) (c : ℝ) (v : I → ℂ) := D - c • (1:Mat I) + vecMulVec v (star v)

theorem brace_act (D : Mat I) (c : ℝ) (v w : I → ℂ) :
    brace D c v *ᵥ w = D *ᵥ w - c • w + (star v ⬝ᵥ w) • v := by
  rw [brace,add_mulVec,sub_mulVec,smul_mulVec,one_mulVec]
  congr 1
  funext i
  simp only [vecMulVec,Matrix.of_apply,mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  ring

theorem brace_unit (hh : D.IsHermitian) (hv : D *ᵥ v = c • v) (hn : star v ⬝ᵥ v = 1)
    (hs : ∀ w, D *ᵥ w = c • w → (star v ⬝ᵥ w) • v = w) :
    IsUnit (brace D c v) := by
  rw [← mulVec_injective_iff_isUnit]
  suffices h : ∀ z, brace D c v *ᵥ z = 0 → z = 0 by
    intro u w he
    exact sub_eq_zero.mp (h _ (by rw [mulVec_sub,he,sub_self]))
  intro z hz
  rw [brace_act] at hz
  have he : star v ⬝ᵥ D *ᵥ z = c • (star v ⬝ᵥ z) := by
    rw [dotProduct_mulVec,← hh.eq,← star_mulVec,hv,star_smul,star_trivial,smul_dotProduct]
  have hp := congrArg (fun x => star v ⬝ᵥ x) hz
  simp only [dotProduct_add,dotProduct_sub,he,dotProduct_smul,hn,smul_eq_mul,mul_one,
    sub_self,zero_add,dotProduct_zero] at hp
  rw [hp,zero_smul,add_zero] at hz
  rw [← hs z (sub_eq_zero.mp hz),hp,zero_smul]

def branch (D : Mat I) (c : ℝ) (v : I → ℂ) := Ring.inverse (brace D c v) *ᵥ v

theorem branch_at (h : IsUnit (brace D c v)) (hv : D *ᵥ v = c • v) (hn : star v ⬝ᵥ v = 1) :
    branch D c v = v := by
  have hz : brace D c v *ᵥ v = v := by rw [brace_act,hv,sub_self,zero_add,hn,one_smul]
  apply mulVec_injective_of_isUnit h
  rw [branch,mulVec_mulVec,Ring.mul_inverse_cancel _ h,one_mulVec,hz]

theorem branch_eigen (h : IsUnit (brace D c v)) (hw : D *ᵥ w = c • w) (hn : w ≠ 0) :
    D *ᵥ branch D c v = c • branch D c v := by
  have hz : (star v ⬝ᵥ w) • branch D c v = w := by
    have hp := brace_act D c v w
    rw [hw,sub_self,zero_add] at hp
    rw [branch,← mulVec_smul,← hp,mulVec_mulVec,Ring.inverse_mul_cancel _ h,one_mulVec]
  have hp : star v ⬝ᵥ w ≠ 0 := by intro he; rw [he,zero_smul] at hz; exact hn hz.symm
  apply (smul_right_injective _ hp)
  dsimp only
  rw [← mulVec_smul,hz,smul_comm,hz,hw]


end EdgeLimit

end Exciton
