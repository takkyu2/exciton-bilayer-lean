module

public import Exciton.EncloseSplit
public import Exciton.SpinLower

/-! Weighted absolute sums of canonical terms and the tail at positive density of marks. -/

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

open Defect Coupled
variable {m k p j : ℕ} {ν u : ℝ} {A : Mat (Fock Z)}

theorem volume_series (T : Type) [Fintype T] (x : ℝ) :
    ∑ s : Finset T, x^s.card = (1+x) ^ Fintype.card T := by
  classical
  simpa only [powerset_univ,prod_const,card_univ] using
    (prod_one_add (f:=fun _ : T => x) univ).symm

omit [DecidableEq ι] in
theorem sum_over_marks (G : Links T ι) (f : Finset ι → Finset T → ℂ)
    (hu : 1 ≤ u) (he : 0 ≤ ε) (hc : 0 ≤ C)
    (hf : ∀ F r, ‖f F r‖ ≤ ε^(F.card+r.card)*C) (j : ℕ) :
    u^j * ∑ F : Finset ι, ∑ r ∈ ((footprint G F)ᶜ).powerset,
      (if j ≤ F.card+r.card then ‖f F r‖ else 0) ≤
        (1+u*ε)^(Fintype.card ι + Fintype.card T)*C := by
  have hp : 0 ≤ u := zero_le_one.trans hu
  rw [pow_add,← volume_series,← volume_series,sum_mul_sum,Finset.sum_mul,Finset.mul_sum]
  refine sum_le_sum fun F _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ ((footprint G F)ᶜ).powerset) (fun _ _ _ => by positivity))
  refine sum_le_sum fun r _ => ?_
  split
  next h =>
    refine (mul_le_mul (pow_le_pow_right₀ hu h) (hf F r) (norm_nonneg _)
      (by positivity)).trans_eq ?_
    rw [← mul_assoc,← mul_pow,pow_add]
  simp only [mul_zero]
  positivity

end Embed.Layout

end Exciton
