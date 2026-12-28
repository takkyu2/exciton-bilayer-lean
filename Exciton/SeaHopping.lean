module

public import Exciton.SeaFields

/-! The one-body hopping exactly intertwines with the commutator in Fock space. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Fermi

open Cold Weak Magnet Virtual Circuit Spread
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {X I J E : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype E] {g : Net X E} {L : Finset X}
    {x y z : X} {U t b γ a : ℝ} {A B C P : Mat I} {K M N : Mat (Finset X)} {H : Mat (Fock X)}


def kinetic (g : Net X E) : Mat (Finset X) := -(oneWay g + (oneWay g)ᴴ)
def step (x y : X) : Mat X := Matrix.single x y 1
def hopping (g : Net X E) : Mat X :=
  -(∑ i, g.amp i • (step (g.dst i) (g.src i) + step (g.src i) (g.dst i)))

theorem kinetic_adj (g : Net X E) : (kinetic g).IsHermitian := by
  simp [IsHermitian,kinetic,add_comm]

omit [Fintype X] in
theorem hopping_adj (g : Net X E) : (hopping g).IsHermitian := by
  simp [IsHermitian,hopping,step,conjTranspose_sum,add_comm]

theorem mode_smul (x : X) (u : ℝ) (V : Mat X) : mode x (u • V) = u • mode x V := by
  rw [← Complex.coe_smul,map_smul,Complex.coe_smul]

theorem mode_single (x y z : X) (D : Mat X) :
    bracket (singleHop x y) (mode z D) = mode z (step x y * D) := by
  have he (i : X) : (step x y * D) i z = if x = i then D y z else 0 := by
    by_cases h : x = i
    · subst i
      simp [step,Matrix.mul_apply,Matrix.single_apply,ite_mul]
    simp [step,Matrix.mul_apply,h]
  change bracket _ (∑ i, D i z • bit i true) = ∑ i, (step x y * D) i z • bit i true
  simp [he,ite_smul,bracket_single,smul_ite]

theorem kinetic_mode (g : Net X E) (x : X) (D : Mat X) :
    bracket (kinetic g) (mode x D) = mode x (hopping g * D) := by
  have he (i j : X) : singleHop i j * mode x D - mode x D * singleHop i j =
      mode x (step i j * D) := mode_single i j x D
  change kinetic g * mode x D - mode x D * kinetic g = _
  simp only [kinetic,oneWay,conjTranspose_sum,conjTranspose_smul,star_trivial,
    hopping,Matrix.neg_mul,Matrix.mul_neg,Matrix.add_mul,Matrix.mul_add,
    Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,map_neg,map_sum,
    mode_smul,map_add,← he,smul_add,smul_sub,sum_add_distrib,sum_sub_distrib]
  simp
  abel

end Fermi

end Exciton
