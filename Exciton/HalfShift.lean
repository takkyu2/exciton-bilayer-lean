module

public import Exciton.SpinRange

/-! Charge centering on the whole Fock space. It leaves every prescribed physical sector unchanged. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Magnet

open Cold
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B C D K : Mat I} {V : Mat J} {v : J → ℂ} {r : ℝ}
open Spread Weak
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {m : ℕ}
    {g : Net X E} {U e : ℝ} {M : Mat (Fixed X m)} {x y z : X} {a b : Fixed X m}
variable {s t : Finset X} {c : Fixed X (m+1)} {σ : X → ℂ}

variable {L : Finset X}
variable {F T : Mat (Finset X)} {v' : Fock X → ℂ}

def mass (X : Type) [Fintype X] [DecidableEq X] := ∑ x : X, singleHop x x

def bias (X : Type) [Fintype X] [DecidableEq X] : Mat (Fock X) :=
  mass X ⊗ₖ 1 - 1 ⊗ₖ mass X

def atHalf (g : Net X E) (U : ℝ) := full g U 0 0 - (U / 2) • bias X

def oneWay (g : Net X E) := ∑ i, (g.amp i) • singleHop (g.dst i) (g.src i)

def drive (g : Net X E) (U : ℝ) := oneWay g + (oneWay g)ᴴ - (U / 2) • mass X

theorem mass_compress (X : Type) [Fintype X] [DecidableEq X] (m : ℕ) :
    (mass X).submatrix (fun s : Fixed X m => s.val) (fun s : Fixed X m => s.val) =
      (m:ℂ) • (1 : Mat (Fixed X m)) := by
  rw [← number_sum]
  ext; simp [mass,O,Matrix.sum_apply]

theorem atHalf_block (g : Net X E) (m : ℕ) (U : ℝ) : block m (atHalf g U) = H g m U 0 0 := by
  have hb (C D : Mat (Fock X)) : block m (C-D) = block m C - block m D := rfl
  rw [atHalf,hb,block_smul,bias,hb,block_kron,block_kron,mass_compress,sub_one,
    smul_kronecker,kronecker_smul,sub_self,smul_zero,sub_zero]
  rfl

theorem atHalf_hermitian (g : Net X E) (U : ℝ) : (atHalf g U).IsHermitian := by
  simp [IsHermitian,atHalf,(full_hermitian ..).eq,bias,mass,conjTranspose_sum,conjTranspose_kronecker]

theorem bar_hop (x y : X) : bar (singleHop x y) = singleHop x y := by
  ext i j
  simp only [bar_apply,singleHop_apply]
  split <;> simp

theorem atHalf_generator (hg : Proper g) (U : ℝ) :
    -atHalf g U = generator (drive g U) (drive g U) (fun x => singleHop x x) U := by
  have h₁ : forward g 0 false = oneWay g ⊗ₖ 1 := by
    rw [forward,oneWay,kron_sum_left]
    simp [weight,smul_kronecker,Complex.coe_smul]
  have h₂ : forward g 0 true = -(1 ⊗ₖ (oneWay g)ᴴ) := by
    rw [forward,oneWay,conjTranspose_sum,kron_sum_right,← Finset.sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [hop_true,ite_eq_right (hg i),zero_sub,kronecker_neg]
    simp [weight,kronecker_smul,Complex.coe_smul]
  have hi : (∑ x : X, hop x x false * hop x x true) =
      mass X ⊗ₖ 1 - ∑ x, singleHop x x ⊗ₖ singleHop x x := by
    simp only [hop_false,hop_diag_true,← mul_kronecker_mul,one_mul,mul_one]
    simp only [kron_sub_right,sum_sub_distrib,mass,kron_sum_left]
  have hd : bar (drive g U) = drive g U := by simp [drive,mass,oneWay,bar_hop]
  have hs (M N Q : Mat (Finset X)) : (M - N) ⊗ₖ Q = M ⊗ₖ Q - N ⊗ₖ Q := by
    ext i j; exact sub_mul _ _ _
  rw [atHalf,full,h₁,h₂,hi,bias,generator]
  simp only [cross,bar_one,hd,bar_hop]
  simp only [conjTranspose_kronecker,conjTranspose_neg,
    conjTranspose_conjTranspose,conjTranspose_one,drive,hs,kron_sub_right,
    add_kronecker,kronecker_add,smul_kronecker,kronecker_smul,smul_sub]
  module

end Magnet

end Exciton
