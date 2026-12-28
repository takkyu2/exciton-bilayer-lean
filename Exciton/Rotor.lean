module

public import Exciton.SpinLaw

/-! The local similarity generator has the exact low-to-high matrix elements. -/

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

def rotor (W : Matrix I J ℂ) (G B : Mat I) :=
  G * B * (W * Wᴴ) - (W * Wᴴ) * B * G

def linearTerm (S A B : Mat I) := B + bracket S A

def secondTerm (S A B : Mat I) := bracket S B + (1/2:ℝ) • bracket S (bracket S A)

omit [DecidableEq I] [DecidableEq J] in
theorem rotor_skew (W : Matrix I J ℂ) (h : A.IsHermitian) (hb : B.IsHermitian) :
    (rotor W A B)ᴴ = -rotor W A B := by
  simp only [rotor,conjTranspose_sub,conjTranspose_mul,conjTranspose_conjTranspose,h.eq,hb.eq,
    Matrix.mul_assoc,neg_sub]

theorem Gapped.high_low (h : Gapped A W γ) : Wᴴ * A = 0 := by
  simpa only [conjTranspose_mul,h.adj.eq,conjTranspose_zero] using congrArg Matrix.conjTranspose h.low

theorem Gapped.high_green (h : Gapped A W γ) : Wᴴ * green h.adj = 0 := by
  simpa only [conjTranspose_mul,(green_hermitian _).eq,conjTranspose_zero]
    using congrArg Matrix.conjTranspose h.green_kills

theorem Gapped.rotor_w (h : Gapped A W γ) (B : Mat I) :
    rotor W (green h.adj) B * W = green h.adj * B * W := by
  rw [rotor,Matrix.sub_mul,Matrix.mul_assoc (W * Wᴴ * B),h.green_kills,Matrix.mul_zero,sub_zero,
    Matrix.mul_assoc,Matrix.mul_assoc W,h.orth,Matrix.mul_one]

theorem Gapped.w_rotor (h : Gapped A W γ) (B : Mat I) :
    Wᴴ * rotor W (green h.adj) B = -(Wᴴ * B * green h.adj) := by
  rw [rotor,Matrix.mul_sub,← Matrix.mul_assoc Wᴴ,← Matrix.mul_assoc Wᴴ,h.high_green,Matrix.zero_mul,
    Matrix.zero_mul,zero_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,h.orth,
    Matrix.one_mul]

theorem Gapped.rotor_cross (h : Gapped A W γ) (B : Mat I) :
    bracket (rotor W (green h.adj) B) A =
      -(W * Wᴴ * B * (1 - W * Wᴴ)) - (1 - W * Wᴴ) * B * (W * Wᴴ) := by
  have ha : W * Wᴴ * A = 0 := by rw [Matrix.mul_assoc,h.high_low,Matrix.mul_zero]
  have ht : A * (W * Wᴴ) = 0 := by rw [← Matrix.mul_assoc,h.low,Matrix.zero_mul]
  change rotor W (green h.adj) B * A - A * rotor W (green h.adj) B = _
  rw [rotor,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc,ha,Matrix.mul_zero,
    Matrix.mul_assoc (W * Wᴴ * B),h.green_id,zero_sub,
    ← Matrix.mul_assoc A,← Matrix.mul_assoc A,h.id_green,← Matrix.mul_assoc A,
    ← Matrix.mul_assoc A,ht,Matrix.zero_mul,Matrix.zero_mul,sub_zero]


end Virtual

end Exciton
