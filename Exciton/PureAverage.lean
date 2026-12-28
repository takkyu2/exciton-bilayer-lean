module

public import Exciton.PortSize
public import Exciton.Subspace

/-! Evaluate the zero-temperature finite-box state on its unique positive normalized matrix. -/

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

variable {N : Mat (Fixed X (m+1))} {P' : Mat (Fixed X (m+2))}

def readAt (M : Mat (Fixed X m)) (P : Mat (Sector X m)) := star (flat M) ⬝ᵥ P *ᵥ flat M

theorem pure_average (h : Connected g U) (hm : m ≤ Fintype.card X)
    (hu : UnitState g U M) (P : Mat (Sector X m)) :
    groundAverage (H_hermitian g m U 0 0) P = readAt M P := by
  let _ := fixed_nonempty hm
  let hh := H_hermitian g m U 0 0
  have hn : (multiplicity hh:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (multiplicity_pos hh).ne'
  rw [groundAverage,div_eq_iff hn,Cold.multiplicity,Complex.ofReal_sum,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : hh.eigenvalues i = bottom hh
  · have ht : rotate hh 1 i i = 1 := by
      rw [rotate,mul_one,show hh.eigenvectorUnitary.valᴴ * hh.eigenvectorUnitary.val = 1 from
        Unitary.coe_star_mul_self hh.eigenvectorUnitary,one_apply_eq]
    obtain ⟨z,hz⟩ := same_ground h hm hu.first hu.nonzero
      (v := (hh.eigenvectorBasis i).ofLp) (by rw [hh.mulVec_eigenvectorBasis,hi]; rfl)
    rw [rotate_entry,one_mulVec,hz,star_smul,smul_dotProduct,dotProduct_smul,hu.unit,
      smul_eq_mul,smul_eq_mul,mul_one] at ht
    rw [rotate_entry,hz,star_smul,mulVec_smul,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,smul_eq_mul,← mul_assoc _ z,ht,one_mul,mul_comm,readAt]
  simp [populations,hi]

theorem pure_g (h : Connected g U) (hm : m ≤ Fintype.card X)
    (hu : UnitState g U M) (x y : X) :
    groundG g m U x y = readAt M (O m x y ⊗ₖ O m x y) := by
  rw [groundG,pure_average h hm hu,block_exciton]

omit [DecidableEq X] in
theorem read_add (M : Mat (Fixed X m)) (P Q : Mat (Sector X m)) :
    readAt M (P+Q) = readAt M P + readAt M Q := by
  rw [readAt,add_mulVec,dotProduct_add]; rfl

omit [DecidableEq X] in
theorem read_sub (M : Mat (Fixed X m)) (P Q : Mat (Sector X m)) :
    readAt M (P-Q) = readAt M P - readAt M Q := by
  rw [readAt,sub_mulVec,dotProduct_sub]; rfl

end Magnet

end Exciton
