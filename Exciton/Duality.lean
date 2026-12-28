module

public import Exciton.Sector
public import Exciton.Gram

/-! Particle–hole reduction in the canonical block, including the phases. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E]
variable {g : Net X E}

/-- No on-site terms are hidden among the hopping amplitudes. -/
def Proper (g : Net X E) := ∀ e, g.dst e ≠ g.src e

@[simp] theorem weight_conj (t a : ℝ) : conj (weight t a) = weight t (-a) := by
  simp [weight, ← Complex.exp_conj]

@[simp] theorem weight_abs (t a : ℝ) : ‖weight t a‖ = |t| := by simp [weight]

@[simp] theorem bar_O (m : ℕ) (x y : X) : bar (O m x y) = O m x y := by ext; simp

def walk (g : Net X E) (m : ℕ) (A : E → ℝ) : Mat (Fixed X m) :=
  ∑ e, weight (g.amp e) (A e) • O m (g.dst e) (g.src e)

def kinetic (g : Net X E) (m : ℕ) (A : E → ℝ) := walk g m A + (walk g m A)ᴴ
def drift (g : Net X E) (m : ℕ) (U : ℝ) (A : E → ℝ) :=
  kinetic g m A - ((U * m / 2 : ℝ) • (1 : Mat (Fixed X m)))

@[simp] theorem bar_walk (g : Net X E) (m : ℕ) (A : E → ℝ) :
    bar (walk g m A) = walk g m (-A) := by simp [walk]
@[simp] theorem bar_kinetic (g : Net X E) (m : ℕ) (A : E → ℝ) :
    bar (kinetic g m A) = kinetic g m (-A) := by simp [kinetic]
@[simp] theorem bar_drift (g : Net X E) (m : ℕ) (U : ℝ) (A : E → ℝ) :
    bar (drift g m U A) = drift g m U (-A) := by simp [drift]
@[simp] theorem kinetic_adj (g : Net X E) (m : ℕ) (A : E → ℝ) :
    (kinetic g m A)ᴴ = kinetic g m A := by simp [kinetic,add_comm]
@[simp] theorem drift_adj (g : Net X E) (m : ℕ) (U : ℝ) (A : E → ℝ) :
    (drift g m U A)ᴴ = drift g m U A := by simp [drift]

theorem forward_first (g : Net X E) (m : ℕ) (A : E → ℝ) :
    block m (forward g A false) = walk g m A ⊗ₖ 1 := by
  simp only [forward,block_sum,block_smul,hop_false,block_kron,sub_one]
  rw [walk,kron_sum_left]
  simp only [smul_kronecker,O]

theorem forward_second (hg : Proper g) (m : ℕ) (B : E → ℝ) :
    block m (forward g B true) = -(1 ⊗ₖ (walk g m (-B))ᴴ) := by
  rw [forward,block_sum,walk,conjTranspose_sum,kron_sum_right,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have he : hop (g.dst e) (g.src e) true = -(1 ⊗ₖ singleHop (g.src e) (g.dst e)) := by
    rw [hop_true,ite_eq_right (hg e),kron_sub_right,kronecker_zero,zero_sub]
  simp only [he,block_smul,show ∀ A : Mat (Fock X), block m (-A) = -block m A from fun _ => rfl,
    block_kron,sub_one,conjTranspose_smul,Complex.star_def,weight_conj,
    Pi.neg_apply,neg_neg,O_adj,kronecker_smul,smul_neg]
  rfl

theorem full_hermitian (g : Net X E) (U : ℝ) (A B : E → ℝ) :
    (full g U A B).IsHermitian := by
  have h (x : X) : (hop x x false * hop x x true)ᴴ = hop x x false * hop x x true := by
    rw [hop_false,hop_diag_true,← mul_kronecker_mul,one_mul,mul_one]
    simp [conjTranspose_kronecker]
  rw [IsHermitian,full,conjTranspose_add,conjTranspose_smul,star_trivial,conjTranspose_sum]
  simp only [h,conjTranspose_add,conjTranspose_neg,conjTranspose_conjTranspose]
  abel

theorem H_hermitian (g : Net X E) (m : ℕ) (U : ℝ) (A B : E → ℝ) :
    (H g m U A B).IsHermitian := by
  rw [IsHermitian,H,← block_adj,(full_hermitian ..).eq]

theorem H_pair (hg : Proper g) (m : ℕ) (U : ℝ) (A B : E → ℝ) :
    H g m U A B =
      -(kinetic g m A ⊗ₖ 1) - 1 ⊗ₖ kinetic g m (-B) +
        U • ((m:ℂ) • (1 : Mat (Sector X m)) - ∑ x : X, O m x x ⊗ₖ O m x x) := by
  have hn (C : Mat (Fock X)) : block m (-C) = -block m C := rfl
  rw [H,full,block_add,block_smul,block_interaction,block_add,hn,
    block_add,block_add,block_adj,block_adj,forward_first,forward_second hg]
  simp only [conjTranspose_neg,conjTranspose_kronecker,conjTranspose_one,
    conjTranspose_conjTranspose,kinetic,add_kronecker,kronecker_add]
  abel

theorem generator_eq (hg : Proper g) (m : ℕ) (U : ℝ) (A B : E → ℝ) :
    -H g m U A B =
      generator (drift g m U A) (drift g m U B) (fun x => O m x x) U := by
  have hl (M N Q : Mat (Fixed X m)) : (M - N) ⊗ₖ Q = M ⊗ₖ Q - N ⊗ₖ Q := by
    ext i j; exact sub_mul _ _ _
  have hc : (m:ℂ) • (1 : Mat (Sector X m)) = (m:ℝ) • (1 : Mat (Sector X m)) := by
    simp only [Nat.cast_smul_eq_nsmul]
  rw [H_pair hg, generator,hc]
  simp only [cross,bar_one,bar_drift,bar_O]
  simp only [drift,hl,kron_sub_right,smul_kronecker,
    kronecker_smul,one_kronecker_one,smul_sub,smul_smul]
  module

theorem heat_pair (hg : Proper g) (m : ℕ) (U β : ℝ) (A B : E → ℝ) :
    heat g m U β A B =
      NormedSpace.exp (generator (β • drift g m U A) (β • drift g m U B)
        (fun x => O m x x) (β*U)) := by
  rw [heat,neg_smul,← smul_neg,generator_eq hg]
  simp only [generator,cross,bar_smul,smul_kronecker,kronecker_smul,smul_add,smul_smul]

theorem H_scale (g : Net X E) (m : ℕ) (U β : ℝ) (A B : E → ℝ) :
    ((-β) • H g m U A B).IsHermitian := by
  rw [IsHermitian,conjTranspose_smul,star_trivial,(H_hermitian ..).eq]

theorem heat_hermitian (g : Net X E) (m : ℕ) (U β : ℝ) (A B : E → ℝ) :
    (heat g m U β A B).IsHermitian := (H_scale ..).exp

end Exciton
