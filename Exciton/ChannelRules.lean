module

public import Exciton.Green

/-! Tensor embeddings for the two species, including unequal input and output spaces. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {A B C R : Mat I} {D : Mat J} {V : Matrix I J ℂ}

variable {I' J' P Q : Type} [Fintype I'] [Fintype J'] [Fintype P] [Fintype Q]

omit [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] [Fintype P] [Fintype Q] in
theorem channel_mul (A : Matrix I I' ℂ) (B : Matrix I' P ℂ) (C : Matrix J J' ℂ)
    (D : Matrix J' Q ℂ) :
    channel A C * channel B D = channel (A*B) (C*D) := by
  rw [channel,channel,channel,← mul_kronecker_mul]
  congr 1
  ext i j
  simp [Matrix.map_apply,Matrix.mul_apply]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Fintype I'] [Fintype J'] in
theorem channel_adjoint (A : Matrix I I' ℂ) (B : Matrix J J' ℂ) :
    (channel A B)ᴴ = channel Aᴴ Bᴴ := by
  ext
  simp [channel,kroneckerMap_apply,Matrix.map_apply,mul_comm]

omit [Fintype I] [Fintype J] in
theorem channel_one : channel (1:Mat I) (1:Mat J) = 1 := by
  simp [channel]

omit [DecidableEq I] [DecidableEq J] in
theorem channel_push {U : Matrix J J' ℂ} {W : Matrix I I' ℂ} {A' : Mat I'} {D' : Mat J'}
    (hw : Through W A A') (hu : Through U D D') :
    Through (channel W U) (channel A D) (channel A' D') := by
  rw [Through,channel_mul,channel_mul,hw,hu]

omit [DecidableEq I] [DecidableEq J] [Fintype I'] [Fintype J'] in
theorem channel_orth {U : Matrix J J' ℂ} {W : Matrix I I' ℂ} [DecidableEq I'] [DecidableEq J']
    (hw : Wᴴ * W = 1) (hu : Uᴴ * U = 1) :
    (channel W U)ᴴ * channel W U = 1 := by
  rw [channel_adjoint,channel_mul,hw,hu,channel_one]

omit [Fintype I] [Fintype J] in
theorem intermediate_hermitian {X : Type} [Fintype X] {P : X → Mat I} {Q : X → Mat J}
    (h : A.IsHermitian) (k : D.IsHermitian) (hp : ∀ x, (P x).IsHermitian)
    (hq : ∀ x, (Q x).IsHermitian) (U : ℝ) :
    (intermediate A D P Q U).IsHermitian := by
  simp only [IsHermitian,intermediate,conjTranspose_sub,conjTranspose_add,channel_adjoint,
    h.eq,k.eq,conjTranspose_one,conjTranspose_smul,star_trivial,conjTranspose_sum,
    fun x => (hp x).eq,fun x => (hq x).eq]

theorem intermediate_push {X : Type} [Fintype X] {P : X → Mat I} {Q : X → Mat J}
    [DecidableEq I'] [DecidableEq J'] {P' : X → Mat I'} {Q' : X → Mat J'}
    {V : Matrix I I' ℂ} {W : Matrix J J' ℂ} {A' : Mat I'} {D' : Mat J'}
    (hv : Through V A A') (hw : Through W D D')
    (hp : ∀ x, Through V (P x) (P' x)) (hq : ∀ x, Through W (Q x) (Q' x))
    (U : ℝ) : Through (channel V W) (intermediate A D P Q U) (intermediate A' D' P' Q' U) :=
  ((channel_push hv .one).add (channel_push .one hw)).sub
    ((Through.sum univ fun x _ => channel_push (hp x) (hq x)).real U)


end Virtual

end Exciton
