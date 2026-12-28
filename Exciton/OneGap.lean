module

public import Exciton.SplitOff

/-! Convert a positive incident gain, a local gap and a bounded count change into a defect estimate. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Defect

open Embed Weak Virtual Circuit
open scoped ComplexOrder ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A B C D P Q S : Mat I} {W : Matrix I J ℂ} {a b c d t : ℝ}

variable {P' B' D' : Mat J} {γ δ : ℝ}
open scoped MatrixOrder
variable {G F H R : Mat I} {x y z : ℝ}

theorem one_gap (ha : A.IsHermitian) (hb : B.IsHermitian) (hp : Well H P γ)
    (hc : Commute A P) (hd : Commute B P) (hx : 0 ≤ x)
    (he : A = B - x • H + G + (F - R))
    (hg : 0 ≤ G) (hf : P * G = G)
    (ht : F ≤ R + z • 1) (hr : R ≤ F + z • 1) :
    SplitOff A B P (x*γ) z := by
  refine ⟨ha,hb,hp.cut,hc,hd,⟨G,?_,?_⟩,⟨x • H,?_,?_⟩⟩
  · rw [Matrix.sub_mul,Matrix.one_mul,hf,sub_self]
  · have hh := smul_le_smul_of_nonneg_left hp.gap hx
    rw [smul_smul] at hh
    calc
      _ ≤ A + x • H := add_le_add le_rfl hh
      _ = B + G + (F-R) := by rw [he]; abel
      _ ≤ _ := add_le_add le_rfl (by rw [sub_le_iff_le_add,add_comm]; exact ht)
  · rw [Matrix.mul_smul,hp.start,smul_zero]
  calc
    B = B + 0 + 0 := by simp
    _ ≤ B + G + (F + z • 1 - R) := add_le_add (add_le_add le_rfl hg) (sub_nonneg.mpr hr)
    _ = _ := by rw [he]; abel


end Defect

end Exciton
