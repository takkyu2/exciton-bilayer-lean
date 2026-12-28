module

public import Exciton.HeatAbsorb
public import Exciton.HeatBlock

/-! The separated generator at inverse temperature beta and its bounded remainder. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
    {A B C P Q R S : Mat I} {D : Mat J} {W : Matrix I J ℂ} {G : Mat K}
    {Y : Matrix K L ℂ} {γ ρ : ℝ}

open scoped MatrixOrder
open intervalIntegral
variable {a b c t : ℝ}

variable {β : ℝ}

def highHeat (W : Matrix I J ℂ) (A B : Mat I) (β : ℝ) :=
  (-β) • (A + outside W * B * outside W)

theorem Gapped.high (h : Gapped A W γ) (hb : ‖B‖ ≤ γ/2) (hβ : 0 < β) :
    Separated (highHeat W A B β) (W*Wᴴ) (outside W) (β*(γ/2)) := by
  refine ⟨?_,h.proj,?_,?_,?_,mul_pos hβ (half_pos h.pos),?_⟩
  · rw [outside,add_comm,sub_add_cancel]
  · simp [IsHermitian]
  · have hx : outside W * (W * Wᴴ) = 0 := by
      rw [← Matrix.mul_assoc,outside_low h.orth,Matrix.zero_mul]
    rw [highHeat,Matrix.smul_mul,Matrix.add_mul,← Matrix.mul_assoc A W,h.low,Matrix.zero_mul,
      Matrix.mul_assoc _ (outside W),hx,Matrix.mul_zero,zero_add,smul_zero]
  · rw [highHeat,Matrix.mul_smul,Matrix.mul_add,Matrix.mul_assoc W Wᴴ A,h.high_low,
      Matrix.mul_zero,zero_add,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc W,
      outside_high h.orth,Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_mul,smul_zero]
  rw [highHeat,symm_real,← neg_mul,← smul_smul]
  exact smul_le_smul_of_nonpos_left (h.absorb hb) (neg_nonpos.mpr hβ.le)

def remnant (A B S : Mat I) (t β : ℝ) :=
  (-β) • (actBy (t • S) (A+t • B) - (A+t • linearTerm S A B))

def budget (A B S : Mat I) (t β : ℝ) :=
  β * (t^2 * ‖secondTerm S A B‖ + cubicBound S A B * |t|^3)

theorem remnant_le [Nonempty I] (A B : Mat I) (ht : |t| * ‖S‖ ≤ 1) (hβ : 0 < β) :
    ‖remnant A B S t β‖ ≤ budget A B S t β := by
  rw [remnant,budget,norm_smul,norm_neg,Real.norm_of_nonneg hβ.le]
  apply mul_le_mul_of_nonneg_left _ hβ.le
  have he := cubic A B ht
  rw [add_comm (t^2 * _)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add he ?_)
  rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (sq_nonneg _)]


end Virtual

end Exciton
