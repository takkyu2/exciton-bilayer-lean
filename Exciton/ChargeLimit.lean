module

public import Exciton.SpinMute

/-! Local norm bounds and compatibility with the two canonical projections. -/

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

variable {f : ℝ → ℝ → ℝ} {μ : ℝ}

variable {z : T → ℂ} {r₀ : ℝ}

variable {l : ι → ℂ}

open Expansion

open Ribbon Cascade
variable {M₀ : Mat (Fock Z)} {b' : ℝ}
open Rotation Orbital
variable {Λ : T → Mat (Fock Z)}
variable {ℰ 𝒜 𝒟 : Finset (Fin n × T)} {o : Fin n × T} {j₀ : Fin n}
variable {F : (Fin n × T) → ℂ}

theorem at_bound (z : Z) : ‖chargeAt z‖ ≤ 2 := by
  have ht : (1:Mat (Finset Z)) = 1*1 := (Matrix.one_mul _).symm
  have hl : ‖channel (singleHop z z) (1:Mat (Finset Z))‖ ≤ 1 := by
    rw [singleHop,ht,← channel_mul]
    exact (norm_mul_le ..).trans ((mul_le_mul (bit_channels _ _).1 (bit_channels _ _).1 (norm_nonneg _) zero_le_one).trans (by simp))
  have hr : ‖channel (1:Mat (Finset Z)) (singleHop z z)‖ ≤ 1 := by
    rw [singleHop,ht,← channel_mul]
    exact (norm_mul_le ..).trans ((mul_le_mul (bit_channels _ _).2 (bit_channels _ _).2 (norm_nonneg _) zero_le_one).trans (by simp))
  rw [chargeAt,psi_same,psi_same]
  exact (norm_sub_le ..).trans ((add_le_add hl hr).trans (by norm_num))

omit [Fintype T] in
theorem q_bound (hK : ∀ a, Fintype.card (D.piece a).X ≤ K) (a : T) :
    ‖D.localQ a‖ ≤ 2 * K := by
  rw [D.q_sum,D.local_p]
  refine (norm_sum_le ..).trans ((sum_le_sum fun i _ => at_bound _).trans ?_)
  rw [sum_const,nsmul_eq_mul,card_univ,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hK a)) (by norm_num)

omit [DecidableEq T] [Fintype T] in
theorem q_section (a : T) (m k : ℕ) : Commute (D.localQ a) (sectionAt Z m k) := by
  have he (b : Bool) : Commute (D.sizeAt a b) (sectionAt Z m k) := by
    rw [← D.resident_matrix]
    show _ * _ = _ * _
    rw [Defect.levels,sectionAt,diagonal_mul_diagonal,diagonal_mul_diagonal]
    simp [mul_comm]
  exact (he false).sub_left (he true)

omit [DecidableEq T] [Fintype T] in
theorem q_q (a c : T) : Commute (D.localQ a) (D.localQ c) := by
  have he (b d : Bool) : Commute (D.sizeAt a b) (D.sizeAt c d) := by
    rw [← D.resident_matrix,← D.resident_matrix]
    show _ * _ = _ * _
    rw [Defect.levels,Defect.levels,diagonal_mul_diagonal,diagonal_mul_diagonal]
    simp [mul_comm]
  exact ((he false false).sub_right (he false true)).sub_left
    ((he true false).sub_right (he true true))

end Layout


end Embed

end Exciton
