module

public import Exciton.DewAnchor

/-! Real part bound independent of the ambient volume using only the endpoint penalty. -/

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

open Expansion
variable {ρ : ℝ} {Y : Finset ι}


variable {ε : ℝ} {c₀ : ℕ} {Ω : Finset ι}

variable (h : Parts D.total (D.pairH G) (D.pairP G) V G.near (2*d) γ b)
variable {z : ι → ℂ} {R₀ : ℝ}

def localLoss (d : ℕ) (γ b C : ℝ) := γ*C^2 + cubeShift d γ b

theorem localLoss_nn (d : ℕ) (hg : 0 < γ) (hb : 0 ≤ b) (C : ℝ) :
    0 ≤ localLoss d γ b C := add_nonneg (by positivity) (shift_ge d hg hb)

include h

theorem thaw_growth (hv : D.Anchored G V F)
    (hp : Packed G.near J) (hd : Disjoint B J) (hg : D.uniform γ)
    (ht : |t| ≤ focusRadius d γ b) (hβ : 0 ≤ β) (hz : ∀ i ∈ J, ‖z i‖*|t| ≤ focusRadius d γ b)
    (hj : J ⊆ F) (hb : B ⊆ F) (hG : G.Degree d) (hs : Small γ b C t d) :
    Growth (D.cubeGen (D.muted_parts h B) J β t (D.thaw G β F) (D.gain G V (β*t^2) B) z)
      (F.card*(β*t^2*localLoss d γ b C)) := by
  have hu := D.cube_limit h hp hd hg ht hβ hz hj hb (D.thaw_adj G β F)
  let h' := D.muted_parts (D.muted_parts h B) J
  have hv' := (hv.mute_more B).mute_more J
  have hl := D.thaw_energy hG hg h.size h'.bounded hv'.1 hv'.2.1 hs hβ
  have hc : (footprint G F).card ≤ 2*F.card := by
    refine (card_biUnion_le ..).trans ?_
    simp [Links.ends,G.proper,mul_comm]
  have hn := hg.1
  refine hu.trans ((add_le_add hl le_rfl).trans ?_)
  rw [← add_smul]
  apply smul_le_smul_of_nonneg_right _ (show (0:Mat (Fock Z)) ≤ 1 from zero_le_one)
  have he := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hc)
    (show 0 ≤ β*t^2*(γ/2*C^2) by positivity)
  push_cast at he
  unfold localLoss
  linarith

end Layout

end Embed

end Exciton
