module

public import Exciton.DewGrowth
public import Exciton.DewLocal

/-! Analytic interpolation with an arbitrary local matrix added to the thermal exponent. -/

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

def orchard (J B F : Finset ι) (β t : ℝ) (M : Mat (Fock Z)) (z : ι → ℂ) :=
  D.cubeGen (D.muted_parts h B) J β t (D.thaw G β F) (D.gain G V (β*t^2) B) z +
    actBy (D.rotorSum h J t z) M

include h

theorem orchard_diff (J B F : Finset ι) (β t : ℝ) (M : Mat (Fock Z)) :
    DiscDiff (D.orchard h J B F β t M) := by
  intro z i
  have hd := D.rotor_diff h J t z i
  exact (D.cube_diff (D.muted_parts h B) J β t _ _ z i).add
    (((diff_exp.comp hd).mul_const M).mul (diff_exp.comp hd.neg))

theorem orchard_mask (hv : D.Anchored G V F) (hp : Packed G.near J) (hd : Disjoint B J)
    (hj : J ⊆ F) (hi : I ⊆ J) (β t : ℝ) (M : Mat (Fock Z)) :
    D.orchard h J B F β t M (mask I) = actBy (D.rotorSum h J t (mask I))
      (D.dropOutside G V F (B ∪ (J \ I)) β t + M) := by
  rw [orchard,D.cube_mask h hp hd hi,D.rotor_mute h hd,dropOutside,act_add,act_add,
    act_trivial (D.thaw_comm h hv hj β t (mask I))]

theorem orchard_norm (hv : D.Anchored G V F) (hG : G.Degree d) (hp : Packed G.near J)
    (hd : Disjoint B J) (hg : D.uniform γ) (ht : |t| ≤ focusRadius d γ b)
    (hβ : 0 ≤ β) (hz : ∀ i ∈ J, ‖z i‖*|t| ≤ focusRadius d γ b)
    (hj : J ⊆ F) (hb : B ⊆ F) (hs : Small γ b C t d)
    (hm : Overlay D.label d M R₀) :
    ‖actBy (-(D.rotorSum h J t z)) (exp (D.orchard h J B F β t M z))‖ ≤
      Real.exp (2*J.card + F.card*(β*t^2*localLoss d γ b C) + R₀) := by
  have hh := D.thaw_growth h hv hp hd hg ht hβ hz hj hb hG hs
  have he := hh.add (Growth.norm (D.act_overlay h hv hG hp hz hm))
  rw [add_assoc,Real.exp_add]
  exact act_bound (by rw [norm_neg]; exact D.rotor_bound h hz) he.exp_le

end Layout

end Embed

end Exciton
