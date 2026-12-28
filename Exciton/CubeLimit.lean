module

public import Exciton.TurnCube

/-! Extensive upper bound for the real part in the new variables. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β : ℝ}
variable {π : Z → T} {G : Links T ι} {g : Net Z R} {a : T} {i j : ι}
    {α : R → ι} {r : R} {θ : R → ℝ} {S : Mat (Finset Z)} {W : Mat (Fock Z)}

namespace Layout
variable (D : Layout T Z U)
variable {c : T}
variable {s : Finset T}
variable {M N : Mat (Fock Z)} {H H' : Mat D.Config}
variable {δ ϕ : ι → ℝ}
open Defect
variable {m k : ℕ} {ν η : ℝ}
variable {w x : ℝ} {V : ι → Mat (Fock Z)}
variable {K : ℕ}
variable {L p n : ℕ} {y : ℝ}

open Thermal
variable {u v τ : ℝ}
variable {C : ℝ}

open Ribbon
variable {J F I B : Finset ι} {g' : Net Z R}

variable (h : Parts D.total (D.pairH G) (D.pairP G) V G.near (2*d) γ b)

variable {z : ι → ℂ}

open Expansion

def cubeShift (d : ℕ) (γ b : ℝ) := focusShift d γ b + Real.exp 2*(b^2/γ)

theorem shift_ge (d : ℕ) (hg : 0 < γ) (hb : 0 ≤ b) : 0 ≤ cubeShift d γ b := by
  unfold cubeShift focusShift rateThree capThree turnCap
  positivity

def cubeCost (p K d : ℕ) (γ b x : ℝ) :=
  Real.exp (x*cubeShift d γ b) * Real.exp (ceiling p K d γ b*(1+x))^2

theorem cubeCost_pos (p K d : ℕ) (γ b x : ℝ) : 0 < cubeCost p K d γ b x := by
  unfold cubeCost
  positivity

include h

theorem cube_limit (hp : Packed G.near J) (hd : Disjoint B J) (hg : D.uniform γ)
    (ht : |t| ≤ focusRadius d γ b) (hβ : 0 ≤ β) (hz : ∀ i ∈ J, ‖z i‖*|t| ≤ focusRadius d γ b)
    (hj : J ⊆ F) (hb : B ⊆ F) (hw : W.IsHermitian) :
    symmPart (D.cubeGen (D.muted_parts h B) J β t W (D.gain G V (β*t^2) B) z) ≤
      symmPart (D.thermal (mute J (mute B V)) β t) + W +
        (β*(γ/2)) • D.faultsAt (footprint G F) +
        (F.card*(β*t^2*cubeShift d γ b)) • (1:Mat (Fock Z)) := by
  have hv := D.packed_form (D.muted_parts h B) hp hg ht hβ hz
  have hu := Growth.norm (D.rotor_gain h hp hg hz B (mul_nonneg hβ (sq_nonneg t)))
  have hn := hg.1
  have hm := h.size
  have hf : footprint G J ⊆ footprint G F := by
    intro a ha
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp ha
    exact mem_biUnion.mpr ⟨i,hj hi,he⟩
  have hd' : D.faultsAt (footprint G J) ≤ D.faultsAt (footprint G F) :=
    sum_le_sum_of_subset_of_nonneg hf (fun a _ _ => (D.base a).well.cut.flip.ge)
  rw [cubeGen,blend,D.rotor_mute h hd,symm_add,symm_add,symm_add,symm_add,symm_self hw,
    add_right_comm _ _ W,add_assoc (_+W)]
  apply le_trans (add_le_add (add_le_add le_rfl hv) hu)
  rw [← add_assoc (_+W),add_assoc (_+W+_),← add_smul]
  refine add_le_add (add_le_add le_rfl (smul_le_smul_of_nonneg_left hd' (by positivity)))
    (smul_le_smul_of_nonneg_right ?_ (show (0:Mat (Fock Z)) ≤ 1 from zero_le_one))
  have h₁ : 0 ≤ focusShift d γ b := by unfold focusShift rateThree capThree turnCap; positivity
  rw [cubeShift,mul_add,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hj)) (by positivity))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hb)) (by positivity))

end Layout

end Embed

end Exciton
