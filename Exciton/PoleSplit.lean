module

public import Exciton.PoleLace

/-! Free part, first derivative and a scalar quadratic error for the exact pair Hamiltonian. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Fermi

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {X I J E : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype E] {g : Net X E} {L : Finset X}
    {x y z : X} {U t b γ a : ℝ} {A B C P : Mat I} {K M N : Mat (Finset X)} {H : Mat (Fock X)}

open Thermal
variable {m n k : ℕ} {D : Mat (Fock X)}

variable {Y R : Type} [Fintype Y] [DecidableEq Y] [Fintype R]
    {f : Net Y R} {O' : Finset Y} {C B' : Matrix X Y ℂ} {Q : Mat (Both X Y)}

variable {A₁ A₂ P₁ : Mat (Fock X)} {B₁ B₂ P₂ : Mat (Fock Y)}
    {δ ρ : ℝ}


def pairFree (g : Net X E) (f : Net Y R) := joined (freePart g) (freePart f)
def pairSlope (g : Net X E) (f : Net Y R) := joined (relative g 0) (relative f 0)
def pairFloor (g : Net X E) (f : Net Y R) := twice (pairBase g f)
def pairLine (X Y : Type) [DecidableEq X] [DecidableEq Y] (m n : ℕ) :=
  twice (line X m ⊗ₖ line Y n)

theorem pairFloor_eq (g : Net X E) (f : Net Y R) :
    pairFloor g f = lace (both g) (both f) := lace_channel ..

theorem pairFloor_line (g : Net X E) (f : Net Y R) (m n : ℕ) :
    pairFloor g f * pairLine X Y m n = twice (joinedPack g f m n) := by
  rw [pairFloor,pairLine,twice_mul,pairBase,← mul_kronecker_mul]; rfl

theorem pairFree_gap (g : Net X E) (f : Net Y R) :
    ∃ r, Well (pairFree g f) (pairFloor g f) r := by
  obtain ⟨γ,h⟩ := free_well g
  obtain ⟨ρ,k⟩ := free_well f
  rw [pairFloor_eq]
  exact ⟨_,joined_gap h k⟩

theorem slope_adj (g : Net X E) (f : Net Y R) : (pairSlope g f).IsHermitian :=
  joined_adj (relative_adj _ _) (relative_adj _ _)

theorem one_expand (hg : Proper g) (U : ℝ) :
    centered g U =
    freePart g + U • relative g 0 + (tangent g U - floorE g U) • (1:Mat (Fock X)) := by
  rw [tangent_eq hg U 0,mul_zero,zero_smul,sub_zero]
  change atHalf g U - floorE g U • (1:Mat (Fock X)) = _
  module

theorem union_join (hg : Proper g) (hf : Proper f) (U : ℝ) :
    unionH g f U = joined (centered g U) (centered f U) := union_eq hg hf U

theorem union_expand (hg : Proper g) (hf : Proper f) (U : ℝ) :
    unionH g f U = pairFree g f + U • pairSlope g f +
      ((tangent g U - floorE g U) + (tangent f U - floorE f U)) • (1:Mat (Both X Y)) := by
  have he (A B : Mat (Fock X)) (D : Mat (Fock Y)) :
      lace (A+B) D = lace A D + lace B D := by rw [lace,add_kronecker]; rfl
  have hi (A : Mat (Fock X)) (B D : Mat (Fock Y)) :
      lace A (B+D) = lace A B + lace A D := by rw [lace,kronecker_add]; rfl
  rw [union_join hg hf,one_expand hg,one_expand hf]
  simp only [joined,pairFree,pairSlope,he,hi,lace_real_l,lace_real_r,lace_id,smul_add,add_smul]
  abel

theorem expansion_pair {b b' r r' : ℝ} (hg : Proper g) (hf : Proper f) (hu : 0 < U)
    (hx : ExpansionAt g a b r U) (hy : ExpansionAt f δ b' r' U) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ b+b' ∧ unionH g f U = pencil (pairFree g f) (pairSlope g f) c U := by
  let s := (tangent g U - floorE g U) + (tangent f U - floorE f U)
  have hp : 0 ≤ s := add_nonneg (sub_nonneg.mpr hx.upper) (sub_nonneg.mpr hy.upper)
  refine ⟨s/U^2,by positivity,?_,?_⟩
  · rw [div_le_iff₀ (by positivity : 0 < U^2)]
    unfold s
    linarith [hx.lower,hy.lower]
  have ht : U*(s/U^2*U) = s := by field_simp
  rw [union_expand hg hf,pencil,correction,smul_add,smul_smul,ht,add_assoc]

end Fermi

end Exciton
