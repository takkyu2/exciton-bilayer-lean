module

public import Exciton.DirectedRise

/-! Number embeddings for two independent ladders, with the intercomponent parity retained. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y E R : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype E] [Fintype R] {g : Net X E} {f : Net Y R}
    {m n : ℕ} {U : ℝ} {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}
    {M : Mat (Fixed X m)} {P : Mat (Fixed Y n)}
    {N : Mat (Fixed X (m+1))} {Q : Mat (Fixed Y (n+1))}

def plant (u : Sector X m → ℂ) := channel (dock m) (dock m) *ᵥ u

def weave (u : Fock X → ℂ) (v : Fock Y → ℂ) (i : Both X Y) :=
  u (i.1.1,i.2.1) * v (i.1.2,i.2.2)

omit [DecidableEq X] [DecidableEq Y] in
theorem separate (A : Matrix (Finset X) (Fixed X m) ℂ)
    (B : Matrix (Finset Y) (Fixed Y n) ℂ)
    (M : Mat (Fixed X m)) (P : Mat (Fixed Y n)) :
    channel (A ⊗ₖ B) (A ⊗ₖ B) *ᵥ flat (M ⊗ₖ P) =
      weave (channel A A *ᵥ flat M) (channel B B *ᵥ flat P) := by
  change channel (A ⊗ₖ B) (A ⊗ₖ B) *ᵥ stack (M ⊗ₖ P) =
    weave (channel A A *ᵥ stack M) (channel B B *ᵥ stack P)
  rw [channel_stack,channel_stack,channel_stack,conjTranspose_kronecker,
    ← mul_kronecker_mul,← mul_kronecker_mul]
  rfl

theorem population_eq (M : Mat (Fixed X m)) (P : Mat (Fixed Y n)) :
    population M P = weave (plant (flat M)) (plant (flat P)) :=
  separate ..

theorem pair_channel (m : ℕ) (x : X) : channel (inc m x) (inc m x) = pair m x := by
  ext; simp only [channel,pair,kroneckerMap_apply,Matrix.map_apply,inc_real]

theorem plant_up (m : ℕ) (x : X) (M : Mat (Fixed X m)) :
    channel (bit x true * dock m) (bit x true * dock m) *ᵥ flat M =
    plant (pair m x *ᵥ flat M) := by
  rw [plant,← pair_channel,mulVec_mulVec,channel_mul,dock_up]

theorem plant_down (m : ℕ) (x : X) (N : Mat (Fixed X (m+1))) :
    channel (bit x false * dock (m+1)) (bit x false * dock (m+1)) *ᵥ flat N =
    plant ((pair m x)ᴴ *ᵥ flat N) := by
  rw [plant,← pair_channel,channel_adjoint,mulVec_mulVec,channel_mul,dock_down]

theorem plant_sign (m : ℕ) (M : Mat (Fixed X m)) :
    channel (parity X * dock m) (parity X * dock m) *ᵥ flat M = plant (flat M) := by
  simp only [plant,dock_sign,channel_left,channel_right,map_pow,map_neg,map_one,
    smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul]

end Virtual

end Exciton
