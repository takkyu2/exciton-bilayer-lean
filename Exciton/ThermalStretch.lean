module

public import Exciton.Secant

/-! Thermal control at a fixed upper bound on the exchange time. -/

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

variable {g' : Net Z R} {b' : ℝ} {V' : ι → Mat (Fock Z)}

def limitFactor (p K : ℕ) :=
  (4:ℝ)^K * Real.exp (4*K*(moveCost p K (2*K+1) + 1)+1)

theorem limitFactor_pos (p K : ℕ) : 0 < limitFactor p K := by
  unfold limitFactor
  positivity

theorem local_limit (p K d : ℕ) (h₁ : β*toll γ (strength γ b d) t ≤ 1)
    (h₂ : β*toll γ C t ≤ 1) :
    factor K (fare p K d β γ b t + 1) β γ C t ≤ limitFactor p K := by
  have hz : moveCost p K (amount K β γ (strength γ b d) t) ≤ moveCost p K (2*K+1) := by
    unfold moveCost amount
    gcongr
  unfold factor limitFactor tollPer fare
  gcongr

def stretch (u : ℝ) (V V' : ι → Mat (Fock Z)) (i : ι) := V' i + u • (V' i - V i)

omit [Fintype ι] [DecidableEq ι] in
theorem stretch_op (hu : 0 ≤ u) (hv : ∀ i, ‖V i‖ ≤ b) (hv' : ∀ i, ‖V' i‖ ≤ b) (i : ι) :
    ‖stretch u V V' i‖ ≤ (1+2*u)*b := by
  unfold stretch
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,Real.norm_of_nonneg hu]
  nlinarith [norm_sub_le (V' i) (V i),hv i,hv' i]

omit [DecidableEq ι] [DecidableEq T] in
theorem stretch_eq (V V' : ι → Mat (Fock Z)) (u β t : ℝ) :
    D.thermal (stretch u V V') β t = D.thermal V' β t +
      u • (D.thermal V' β t - D.thermal V β t) := by
  simp only [thermal,bare,stretch,sum_add_distrib,← smul_sum,sum_sub_distrib]
  module

end Layout

end Embed

end Exciton
