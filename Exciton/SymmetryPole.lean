module

public import Exciton.SymmetryHamiltonian

/-! Constancy of the microscopic highest-weight polarization on a site orbit. -/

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

open Virtual
variable {σ₁ : Equiv.Perm X} {σ₂ : Equiv.Perm E}

theorem read_unitary (h : Connected g U) (hm : m ≤ Fintype.card X)
    (hu : UnitState g U M) {W A B : Mat (Sector X m)}
    (hw : Wᴴ * W = 1) (hh : Through W (H g m U 0 0) (H g m U 0 0))
    (hk : Through W A B) : readAt M A = readAt M B := by
  obtain ⟨c,hc⟩ := same_ground h hm hu.first hu.nonzero (through_vec hh hu.first)
  have hn : star (W *ᵥ flat M) ⬝ᵥ W *ᵥ flat M = 1 := by
    rw [inner_swap,mulVec_mulVec,hw,one_mulVec,hu.unit]
  rw [hc,star_smul,smul_dotProduct,dotProduct_smul,hu.unit,smul_eq_mul,smul_eq_mul,mul_one] at hn
  calc
    _ = star (W *ᵥ flat M) ⬝ᵥ A *ᵥ W *ᵥ flat M := by
      rw [hc,star_smul,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,
        smul_eq_mul,← mul_assoc,hn,one_mul,readAt]
    _ = _ := by
      rw [mulVec_mulVec,hk,← mulVec_mulVec,inner_swap,mulVec_mulVec,hw,one_mulVec,readAt]

theorem Symmetry.polarized (hs : Symmetry g σ₁ σ₂) (h : Connected g U)
    (hm : m ≤ Fintype.card X) (hu : UnitState g U M) (x : X) :
    polarization M (σ₁ x) = polarization M x := by
  obtain ⟨W,hw⟩ := symmetry_sector σ₁ m
  exact read_unitary h hm hu (channel_orth hw.unit hw.unit) (hw.hamiltonian h.proper hs U)
    ((hw.relay_move x x).sub .one)

def replica (g : Net X E) (x y : X) : Prop :=
  ∃ σ : Equiv.Perm X, ∃ τ : Equiv.Perm E, Symmetry g σ τ ∧ σ x = y

theorem replica.polarized (hc : replica g x y) (h : Connected g U)
    (hm : m ≤ Fintype.card X) (hu : UnitState g U M) :
    polarization M y = polarization M x := by
  obtain ⟨σ,τ,hs,rfl⟩ := hc
  exact hs.polarized h hm hu x

end Magnet

end Exciton
