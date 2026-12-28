module

public import Exciton.AtomPart

/-! Normalization of the virtual transfer between two singletons. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atom
set_option synthInstance.maxSize 512

open Torus Magnet Cold Embed Spread Weak Virtual
open scoped ComplexOrder ComplexConjugate Kronecker MatrixOrder
variable {E R : Type} [Fintype E] [Fintype R] {g : Net Unit E} {f : Net Unit R} {U : ℝ}
  {n m : ℕ}

abbrev Left := Virtual.Duo Unit Unit 1 0
abbrev Right := Virtual.Duo Unit Unit 0 1
abbrev send := Virtual.transfer 0 0 (1 : Mat Unit)

theorem sends : send * sendᴴ = 1 := by
  have he : send = inc 0 () ⊗ₖ (inc 0 ())ᴴ := by
    simp [send,Virtual.transfer]
  rw [he,conjTranspose_kronecker,conjTranspose_conjTranspose,
    ← mul_kronecker_mul,inc_pair,inc_inverse]
  simp [probe_val]

theorem solution_one (h : Connected g U) (k : Connected f U) :
    solution (pairPart g f 1 0 U) (pairPart g f 0 1 U)
      (pairProbe Unit Unit 1 0) (pairProbe Unit Unit 0 1) U send =
      U⁻¹ • send := by
  have ha : UnitState g U (1 : Mat (Fixed Unit 1)) :=
    one_state h (show 1 ≤ Fintype.card Unit by decide) ▸ h.unit (by decide)
  have hb : UnitState g U (1 : Mat (Fixed Unit 0)) :=
    one_state h (show 0 ≤ Fintype.card Unit by decide) ▸ h.unit (by decide)
  have hc : UnitState f U (1 : Mat (Fixed Unit 1)) :=
    one_state k (show 1 ≤ Fintype.card Unit by decide) ▸ k.unit (by decide)
  have hd : UnitState f U (1 : Mat (Fixed Unit 0)) :=
    one_state k (show 0 ≤ Fintype.card Unit by decide) ▸ k.unit (by decide)
  symm
  apply (pair_recognizes Unit Unit 0 0).unique (pair_rest h.proper k.proper ha hd)
    (pair_rest h.proper k.proper hb hc) h.repels
  rw [transfer_cost h k,smul_inv_smul₀ h.repels.ne']

theorem value (h : Connected g U) (k : Connected f U) :
    Virtual.exchange g f U (1 : Mat (Fixed Unit 0)) (1 : Mat (Fixed Unit 1))
      1 1 (1 : Mat Unit) = 2 / (U:ℂ) := by
  let : Nonempty (Fixed Unit 1) := fixed_nonempty (by decide)
  let : Nonempty (Fixed Unit 0) := fixed_nonempty (by decide)
  have hs : Fintype.card Left = 1 := Fintype.card_eq_one_iff.mpr
    ⟨Classical.arbitrary _,fun _ => Subsingleton.elim _ _⟩
  unfold Virtual.exchange Virtual.coefficient
  rw [one_kronecker_one,one_kronecker_one,Matrix.mul_one,solution_one h k]
  change Virtual.pairing (1 : Mat Left) send (U⁻¹ • send) = _
  rw [Virtual.pairing,Matrix.one_mul,conjTranspose_smul,star_trivial,Matrix.mul_smul,
    Matrix.smul_mul,sends,trace_add,trace_smul,trace_one]
  change U⁻¹ • ((Fintype.card Left:ℕ):ℂ) + U⁻¹ • ((Fintype.card Left:ℕ):ℂ) = _
  rw [hs]
  simp [Complex.real_smul,div_eq_mul_inv,two_mul]

end Atom

end Exciton
