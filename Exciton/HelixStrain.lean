module

public import Exciton.HelixPeel
public import Exciton.HelixStep

/-! From a rotation invariant interaction to a difference bound by level-set induction. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Knots

variable {I : Type} [DecidableEq I] {F : (I → ℝ) → ℝ} {K : I → I → ℝ}

variable [Fintype I] {x y u v a b : I → ℝ} {c d : ℝ} {S : Finset I}

theorem FlatBound.ordered (h : FlatBound F K) (hr : Rigid F) (hn : ∀ i j, 0 ≤ K i j)
    (he : ∀ i j, K i j = K j i) (hv : concordant u v) (x : I → ℝ) :
    |bend F x u v| ≤ strain K u v := by
  classical
  generalize hm : (univ.image u).card = m
  induction m using Nat.strong_induction_on generalizing u x with
  | ind m ih =>
    by_cases hc : ∀ i j, u i = u j
    · have ht : ∃ c, u = (fun _ => c) := by
        rcases isEmpty_or_nonempty I with hi|hi
        · exact ⟨0,funext fun k => isEmptyElim k⟩
        obtain ⟨i⟩ := hi
        exact ⟨u i,funext fun j => hc j i⟩
      obtain ⟨c,rfl⟩ := ht
      simp only [bend,diff,hr _ c,sub_self,abs_zero,strain,mul_zero,zero_mul,sum_const_zero,
        le_refl]
    obtain ⟨a,b,c,d,hu,hd,hs,hb,hc',ht⟩ := peel hv hc
    have hl := ih _ (ht.trans_eq hm) hc' (x+a) rfl
    have hh := h.step_cost hr hn he hd hs x
    rw [strain_add K v hb,hu,bend_swap,bend_add,bend_swap F x v a,bend_swap F (x+a) v b]
    exact (abs_add_le ..).trans (add_le_add hh hl)

theorem FlatBound.strain_sq (h : FlatBound F K) (hr : Rigid F) (hn : ∀ i j, 0 ≤ K i j)
    (he : ∀ i j, K i j = K j i) (x u : I → ℝ) :
    |F (x+u) + F (x-u) - 2*F x| ≤ ∑ i, ∑ j, K i j * (u i - u j)^2 := by
  have hh := h.ordered hr hn he (u:=u) (v:=u) (fun _ _ h => h.le) (x-u)
  have ha : bend F (x-u) u u = F (x+u) + F (x-u) - 2*F x := by
    simp only [bend,diff,sub_add_cancel]
    ring
  simpa only [ha,strain,mul_assoc,← sq,sq_abs] using hh

end Knots

end Exciton
