module

public import Exciton.SpinProduct

/-! The entire lattice has exactly one state for each local tuple of low-band occupations. -/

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

omit [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z] in
theorem atom_trace (a : T) (i : D.Spin a) :
    (atom (D.piece a).positive i i).trace = 1 := by
  rw [Matrix.trace]
  refine Eq.trans ?_ (wave_unit (D.piece a).positive i)
  unfold dotProduct
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply,atom,unit_entry,mul_comm]
  rfl

omit [Fintype T] in
theorem count_trace (s : Finset T) (u : D.Config) :
    (∏ a ∈ s, (Fintype.card (Fock (D.piece a).X):ℂ)) * (D.units s u u).trace =
      Fintype.card (Fock Z) := by
  induction s using Finset.induction_on with
  | empty => simp [D.units_empty]
  | @insert a s ha ih =>
    have hh := trace_factor (D.piece a).injective (B:=D.units s u u)
      (fun A => D.units_comm u u fun c hc =>
        D.external_commute (show a ≠ c from fun he => ha (he.symm ▸ hc)) _ _)
      (atom (D.piece a).positive (u a) (u a))
    rw [D.atom_trace,one_mul] at hh
    rw [prod_insert ha,D.units_add ha,mul_comm (Fintype.card _:ℂ),mul_assoc,unit,hh]
    exact ih

omit [DecidableEq T] [DecidableEq Z] in
theorem lattice_size : ∏ a, Fintype.card (Fock (D.piece a).X) = Fintype.card (Fock Z) := by
  have he := Fintype.card_congr (Equiv.ofBijective D.atSite D.bijective)
  change Fintype.card (Σ a, (D.piece a).X) = Fintype.card Z at he
  rw [Fintype.card_sigma] at he
  simp only [Fock,Fintype.card_prod,Fintype.card_finset,prod_mul_distrib,
    prod_pow_eq_pow_sum,he]

theorem units_trace (u : D.Config) : (D.units univ u u).trace = 1 := by
  have hh := D.count_trace univ u
  rw [← Nat.cast_prod,D.lattice_size] at hh
  exact (mul_left_cancel₀ (show (Fintype.card (Fock Z):ℂ) ≠ 0 by positivity))
    (hh.trans (mul_one _).symm)

end Layout


end Embed

end Exciton
