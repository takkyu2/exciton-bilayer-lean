module

public import Exciton.ExteriorGas

/-! Resampling one coordinate of a finite product measure. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed.Layout

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {I J K : Type} [Fintype I] [Fintype J] [DecidableEq I]

omit [Fintype I] [Fintype J] in
theorem wheel_inverse (i : I) :
    Function.Involutive (fun p : (I → J) × J => (Function.update p.1 i p.2, p.1 i)) := by
  intro p
  simp [Function.update_idem]

theorem resample (i : I) (f : (I → J) → Mat K) :
    ∑ u, ∑ j : J, f (Function.update u i j) = (Fintype.card J:ℂ) • ∑ u, f u := by
  let e := (wheel_inverse (J:=J) i).toPerm
  have he := Equiv.sum_comp e (fun p => f p.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  simp only [sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℂ,← Finset.smul_sum] at he
  exact he

variable [Fintype K] [DecidableEq K]
variable {X : Finset I → (I → J) → Mat K} {P : I → J → Mat K}

omit [Fintype I] [Fintype J] in
theorem resample_free
    (step : ∀ i s, i ∉ s → ∀ u, X (insert i s) u = P i (u i) * X s u)
    (start : ∀ u, X ∅ u = 1)
    {i : I} {s : Finset I} (hi : i ∉ s) (u : I → J) (j : J) :
    X s (Function.update u i j) = X s u := by
  induction s using Finset.induction_on with
  | empty => rw [start,start]
  | @insert p s hp ih =>
    simp only [mem_insert,not_or] at hi
    rw [step p s hp,step p s hp u,ih hi.2,Function.update_of_ne (Ne.symm hi.1)]

theorem resample_all
    (step : ∀ i s, i ∉ s → ∀ u, X (insert i s) u = P i (u i) * X s u)
    (start : ∀ u, X ∅ u = 1)
    (avg : ∀ i, ∑ j, P i j = (Fintype.card J:ℂ) • 1) (hn : 0 < Fintype.card J)
    (s : Finset I) :
    ∑ u, X s u = (Fintype.card J:ℂ)^Fintype.card I • 1 := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [start,sum_const,card_univ,Fintype.card_fun,← Nat.cast_smul_eq_nsmul ℂ,Nat.cast_pow]
  | @insert i s hi ih =>
    have he : (Fintype.card J:ℂ) ≠ 0 := by positivity
    apply (smul_right_injective _ he)
    dsimp only
    rw [← resample i,← ih,Finset.smul_sum]
    refine sum_congr rfl fun u _ => ?_
    simp only [step i s hi,resample_free step start hi,Function.update_self]
    rw [← Finset.sum_mul,avg,Matrix.smul_mul,Matrix.one_mul]

end Embed.Layout

end Exciton
