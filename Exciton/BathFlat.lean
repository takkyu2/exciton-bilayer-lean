module

public import Exciton.BathSystem

/-! Vanishing coordinate oscillations imply constancy, also on the empty product. -/

@[expose] public section
noncomputable section
open Finset Function
namespace Exciton.Bath
set_option backward.isDefEq.respectTransparency false

variable {I T : Type} [DecidableEq I] [Fintype T] [Nonempty T]
    {p f g : (I → T) → ℝ} {i j : I} {x y : I → T} {a b : T} {d : ℝ}


variable [Fintype I]

theorem flat (h : ∀ i, osc f i = 0) (x y : I → T) : f x = f y := by
  suffices hr : ∀ s : Finset I, ∀ z : I → T, (∀ i ∉ s, z i = y i) → f z = f y from
    hr univ x (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro z hz
    exact congrArg f (funext fun i => hz i (notMem_empty _))
  | @insert i s hi ih =>
    intro z hz
    have h₀ := le_osc f i z (y i)
    rw [h,abs_nonpos_iff,sub_eq_zero] at h₀
    refine h₀.trans (ih _ fun j hj => ?_)
    by_cases he : j = i
    · subst j
      exact update_self _ _ _
    rw [update_of_ne he]
    exact hz _ (by simp only [mem_insert,not_or]; exact ⟨he,hj⟩)

theorem Law.unique (h : Law p) (f : (I → T) → ℝ) (hs : system p f = 0)
    (hf : ∀ i, osc f i = 0) : f = 0 := by
  have hh := h.mean f
  rw [hs] at hh
  funext x
  unfold avg at hh
  have hk (y : I → T) : p y * f y = p y * f x := by rw [flat hf y x]
  simp only [Pi.zero_apply,mul_zero,sum_const_zero,hk,← sum_mul,h.norm,one_mul] at hh
  exact hh.symm

theorem osc_zero (i : I) : osc (0 : (I → T) → ℝ) i = 0 :=
  le_antisymm (osc_le fun _ _ => by simp) (osc_nn ..)

end Exciton.Bath
