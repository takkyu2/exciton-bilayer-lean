module

public import Exciton.BackdropGain

/-! Uniform real-part estimate about a background of arbitrarily many exchanges. -/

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
include h

theorem margin_limit (hp : Packed G.near J) (hd : Disjoint B J) (hg : D.uniform γ)
    (ht : |t| ≤ focusRadius d γ b) (hβ : 0 ≤ β) (hz : ∀ i ∈ J, ‖z i‖*|t| ≤ focusRadius d γ b)
    (hj : J ⊆ F) (hb : G.Degree d) (ha : ∀ i, (V i).IsHermitian) (hw : W.IsHermitian) :
    symmPart (D.cubeGen (D.muted_parts h B) J β t W (D.gain G V (β*t^2) B) z) ≤
      symmPart (D.thermal (mute J (mute B V)) β t) + W +
        (β*(γ/2)) • D.faultsAt (footprint G F) +
        D.gain G V (β*t^2) (B \ incident G (footprint G F)) +
        (marginCount d F.card*(β*t^2*cubeShift d γ b)) • (1:Mat (Fock Z)) := by
  have hv := D.packed_form (D.muted_parts h B) hp hg ht hβ hz
  have hu := Growth.norm (D.rotor_gain h hp hg hz (B ∩ incident G (footprint G F))
    (mul_nonneg hβ (sq_nonneg t)))
  have hn := hg.1
  have hm := h.size
  have hf : footprint G J ⊆ footprint G F := by
    intro a ha
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp ha
    exact mem_biUnion.mpr ⟨i,hj hi,he⟩
  have hd' : D.faultsAt (footprint G J) ≤ D.faultsAt (footprint G F) :=
    sum_le_sum_of_subset_of_nonneg hf (fun a _ _ => (D.base a).well.cut.flip.ge)
  rw [cubeGen,blend,D.rotor_mute h hd,D.rotate_split h hj,symm_add,symm_add,symm_add,symm_add,
    symm_self hw,symm_add _ (D.gain G V _ (B \ _)),symm_self (D.gain_adj G ha _ _),
    add_right_comm _ _ W,add_assoc (_+W),← add_assoc,add_right_comm _ _ (D.gain G V _ (B \ _))]
  apply le_trans (add_le_add (add_le_add (add_le_add le_rfl hv) le_rfl) hu)
  rw [← add_assoc (_+W),add_right_comm _ _ (D.gain G V _ (B \ _)),add_assoc (_+W+_+_),← add_smul]
  refine add_le_add (add_le_add (add_le_add le_rfl (smul_le_smul_of_nonneg_left hd' (by positivity))) le_rfl)
    (smul_le_smul_of_nonneg_right ?_ (show (0:Mat (Fock Z)) ≤ 1 from zero_le_one))
  have h₁ : 0 ≤ focusShift d γ b := by unfold focusShift rateThree capThree turnCap; positivity
  rw [cubeShift,mul_add,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    ((card_le_card hj).trans (show F.card ≤ marginCount d F.card by unfold marginCount; nlinarith))) (by positivity))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (at_margin hb F B)) (by positivity))

end Layout

end Embed

end Exciton
