module

public import Exciton.ExteriorJoint

/-! The reciprocal trace of the local low bands costs a constant per island. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed.Layout

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β x ε C ρ : ℝ}
    {G : Links T ι} {g : Net Z R} {α : R → ι} {θ : R → ℝ} {δ ϕ : ι → ℝ}
    {V : ι → Mat (Fock Z)} {s r : Finset T} {F I J B : Finset ι}
    {M N : Mat (Fock Z)} {R₀ : ℝ}
variable (D : Layout T Z U)
open Defect Coupled Desk
open scoped Kronecker
variable {Y : Type} [Fintype Y] [DecidableEq Y]
    {e : Y ≃ D.Config} {H K : Mat D.Config} {A B : Mat (Fock Z)}
    {J L : Mat (Fock Z × Y)}
variable {k : ℕ}

theorem force_price (hk : ∀ a, Fintype.card (D.piece a).X ≤ k) (s : Finset T) :
    ‖(meanTrace (D.force s))⁻¹‖ ≤ ((4:ℝ)^k)^s.card := by
  have h := D.idle_bound (show (0:Mat (Fock Z)).IsHermitian by simp) hk s
    (fun _ _ _ => Commute.zero_right _)
  rw [massOf,exp_zero,Matrix.one_mul,trace_one,Complex.natCast_re] at h
  rw [norm_inv,inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (D.force_weight s)),
    meanTrace,norm_div,Complex.norm_natCast,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  exact h.trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by positivity))

end Embed.Layout

end Exciton
