module

public import Exciton.FragmentExpand

/-! Exact regrouping at fixed clock time, with no divisions by the one-cell weights. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Fragments

open Census
variable {I E K : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    [Fintype K] [DecidableEq K] {G : I → Finset I} {A B C : Finset I}
    {f : Finset K → Finset I} {P Q : Finset K} {S T : Finset E}
    {N : I → Finset E} {a : I → E → ℂ} {w : E → ℂ}
    {g : Finset K → Finset E → ℂ} {D : Finset E → I → ℂ} {b : I → ℂ}
    {F : Finset I → Finset E → ℂ}

omit [Fintype E] [DecidableEq E] in
theorem expand_single (h : Cover G f) (S : Finset E) (D : Finset E → I → ℂ)
    (g : Finset K → Finset E → ℂ) (v : I → ℂ) :
    (∑ P, g P S * ∏ i ∈ (f P)ᶜ, (D S i + v i)) =
      ∑ B : Finset I, (∏ i ∈ Bᶜ, v i) * groupSum f g D B S := by
  simp only [expand_free,group_eq h,sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun B _ => sum_congr rfl fun P _ => ?_
  split <;> ring

omit [Fintype E] [DecidableEq E] in
theorem fixed_sum (h : Cover G f) (S : Finset E) (w : E → ℂ) (a : I → E → ℂ)
    (g : Finset K → Finset E → ℂ) (V : Finset E → I → ℂ)
    (he : ∀ S i, D S i = V S i - b i * ∏ p ∈ S, a i p) :
    (∑ P, (∏ p ∈ S, w p) * (g P S * ∏ i ∈ (f P)ᶜ, V S i)) =
      ∑ B : Finset I, (∏ i ∈ Bᶜ, b i) * item w a (groupSum f g D) B S := by
  have hh (i) : V S i = D S i + b i * ∏ p ∈ S, a i p := by rw [he,sub_add_cancel]
  simp only [hh,← mul_sum]
  rw [expand_single h S D g (fun i => b i * ∏ p ∈ S, a i p),mul_sum]
  refine sum_congr rfl fun B _ => ?_
  simp only [item,pulse,prod_mul_distrib]
  rw [prod_comm (s:=Bᶜ) (t:=S)]
  ring

omit [DecidableEq E] in
theorem into_groups (h : Cover G f) (w : E → ℂ) (a : I → E → ℂ)
    (g : Finset K → Finset E → ℂ) (V : Finset E → I → ℂ)
    (he : ∀ S i, D S i = V S i - b i * ∏ p ∈ S, a i p) :
    dressed f g w V =
      ∑ B : Finset I, (∏ i ∈ Bᶜ, b i) * ∑ S : Finset E, item w a (groupSum f g D) B S := by
  rw [dressed,sum_comm]
  simp only [fixed_sum h _ w a g V he,mul_sum]
  rw [sum_comm]

end Fragments

end Exciton
