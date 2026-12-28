module

public import Exciton.IslandSupport

/-! Scale the local conjugation error at fixed exchange temperature, retaining the exact high-sector weight. -/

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
variable {J : Finset ι} {g' : Net Z R}


def rateOne (d : ℕ) (γ b : ℝ) := capOne (2*b/γ) b (2*d) * (2*d:ℕ)
def rateThree (d : ℕ) (γ b : ℝ) := capThree (2*b/γ) b (2*d)
def pressureGuard (s : Finset T) (d : ℕ) (β t γ b : ℝ) :=
  (β * rateOne d γ b) • D.faultsAt s +
    (β*t^2*rateThree d γ b) • (1:Mat (Fock Z))

omit [Fintype T] [DecidableEq T] in
theorem guard_ge (hβ : 0 ≤ β) (hg : 0 < γ) (hb : 0 ≤ b) (s : Finset T) (d : ℕ) (t : ℝ) :
    0 ≤ D.pressureGuard s d β t γ b := by
  unfold pressureGuard rateOne rateThree capOne capThree turnCap
  exact add_nonneg (smul_nonneg (by positivity) (D.faultsAt_ge s))
    (smul_nonneg (by positivity) zero_le_one)

theorem scale_guard (h : Parts D.total (D.pairH G) (D.pairP G) V G.near (2*d) γ b)
    (hj : J.card ≤ 2*d) (ht : |t| ≤ 1) (hr : |t| * (↑(2*d:ℕ)*(2*b/γ)) ≤ 1)
    (hβ : 0 ≤ β) :
    Guard (actBy (t • ∑ i ∈ J, h.generator i) (D.thermal V β t) - D.blend G V J β t)
      (|t| • D.pressureGuard (footprint G J) d β t γ b) := by
  have hb := h.size
  have hg := h.positive
  have hu := (h.focal hj ht hr).expand (add_le_add (smul_le_smul_of_nonneg_left
    (D.footprint_cost G hj) (show 0 ≤ capOne (2*b/γ) b (2*d) * |t| by unfold capOne; positivity))
    le_rfl)
  rw [thermal,bare,act_real,D.blend_eq h,← smul_sub]
  have hx := hu.scale (-β)
  rw [abs_neg,abs_of_nonneg hβ] at hx
  convert hx using 1
  unfold pressureGuard rateOne rateThree
  rw [show t^2 = |t|^2 by rw [sq_abs]]
  module

end Layout

end Embed

end Exciton
