module

public import Exciton.GuardHeat

/-! Conservation of arbitrary common sectors by the local rotation and invariance of each thermal trace. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Circuit

open Weak Virtual
open scoped ComplexOrder ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A B C D P Q S : Mat I} {W : Matrix I J ℂ} {a b c d t : ℝ}
variable {E : Type} [Fintype E] {R V F : E → Mat I}
variable {N : E → Finset E} {Δ : ℕ} {T : Finset E} {e : E}
open scoped MatrixOrder
variable {P₀ H₀ : E → Mat I} {γ : ℝ}

namespace Parts
variable (h : Parts A H₀ P₀ V N Δ γ b)
include h

theorem generator_preserves (hc : ∀ i, Commute (H₀ i) C) (hv : ∀ i, Commute (V i) C) :
    Commute (∑ i, h.generator i) C := by
  change (∑ i, h.generator i)*C = C*(∑ i, h.generator i)
  rw [Matrix.sum_mul,Matrix.mul_sum]
  exact sum_congr rfl fun i _ => ((h.well i).pivot_commutes (hc i) (hv i)).eq

theorem preserve (hs : Wᴴ * W = 1) (ha : Commute A (W*Wᴴ)) (hp : ∀ i, Commute (H₀ i) (W*Wᴴ))
    (hv : ∀ i, Commute (V i) (W*Wᴴ)) (t β : ℝ) :
    (exp ((-β) • corner W (converted A h.generator V t))).trace =
      (exp ((-β) • corner W (A+t • ∑ e, V e))).trace := by
  have hh : Commute (∑ i, V i) (W*Wᴴ) := by
    change (∑ i, V i)*(W*Wᴴ) = (W*Wᴴ)*(∑ i, V i)
    rw [Matrix.sum_mul,Matrix.mul_sum]
    exact sum_congr rfl fun i _ => (hv i).eq
  rw [converted,through_action hs ((h.generator_preserves hp hv).smul_left _)
    (ha.add_left (hh.smul_left _)),action_trace]

omit [Fintype J] in
theorem projected [DecidableEq E] (hs : Wᴴ * W = 1) (hd : ∑ i, H₀ i ≤ d • A)
    (ht : |t| ≤ 1) (hr : 2*(2*b/γ)*Δ*|t| ≤ 1/2) :
    Guard (corner W (converted A h.generator V t) -
        corner W (A + t^2 • ∑ e, h.effective e))
      (corner W (fraction b γ d Δ t • A) +
        (Fintype.card E * remainder b γ Δ t) • (1:Mat J)) := by
  have he := (h.energy hd ht hr).corner W
  simpa only [corner,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hs] using he

end Parts


end Circuit

end Exciton
