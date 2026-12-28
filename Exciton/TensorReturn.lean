module

public import Exciton.TensorLocal

/-! Return amplitude of a mixed two-site tensor at the next weight. -/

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

theorem site_return (m : ℕ) (hx : x ∈ L) (hy : y ∈ L) :
    (up (m+1) L)ᴴ * (pair (m+1) x * polar (m+1) y) =
      pair m x * polar m y * (up m L)ᴴ + (O (m+1) x y ⊗ₖ O (m+1) x y) +
      (O (m+1) x y ⊗ₖ O (m+1) x y) - vertical (m+1) x y := by
  rw [← Matrix.mul_assoc,pair_turn _ hx,source_step,Matrix.sub_mul,Matrix.mul_assoc,
    polar_return _ hy,Matrix.mul_add,Matrix.mul_add,← Matrix.mul_assoc,pair_product,
    block_exciton,vertical]

theorem mixed_return (m : ℕ) (hx : x ∈ L) (hy : y ∈ L) :
    (up (m+1) L)ᴴ * mixed (m+1) x y - mixed m x y * (up m L)ᴴ =
      transverse (m+1) x y + transverse (m+1) x y -
      (vertical (m+1) x y + vertical (m+1) x y) := by
  rw [mixed,mixed,Matrix.mul_add,Matrix.add_mul,site_return m hx hy,
    site_return m hy hx,vertical_comm _ y x,transverse]
  abel

end Magnet

end Exciton
