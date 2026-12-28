module

public import Exciton.Model

/-! Mixed finite differences on edge sets. No positivity assumption on the weights. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Expansion
variable {E : Type} [DecidableEq E] {e : E} {I T : Finset E}

/-- Keep every marked edge at least once, freely sum over the background. -/
def mixed (f : Finset E → ℂ) (I : Finset E) :=
  ∑ S ∈ I.powerset, (-1:ℂ) ^ (I.card - S.card) * f S

omit [DecidableEq E] in
@[simp] theorem mixed_empty (f : Finset E → ℂ) : mixed f ∅ = f ∅ := by simp [mixed]

omit [DecidableEq E] in
theorem mixed_congr {f g : Finset E → ℂ} (h : ∀ S ⊆ I, f S = g S) :
    mixed f I = mixed g I :=
  sum_congr rfl fun S hS => congrArg _ (h S (mem_powerset.mp hS))

theorem mixed_insert (f : Finset E → ℂ) (he : e ∉ I) :
    mixed f (insert e I) = mixed (fun S => f (insert e S)) I - mixed f I := by
  rw [mixed,sum_powerset_insert he,mixed,mixed]
  have h₁ (S : Finset E) (hS : S ∈ I.powerset) :
      (insert e I).card - (insert e S).card = I.card - S.card := by
    have hn : e ∉ S := fun h => he (mem_powerset.mp hS h)
    rw [card_insert_of_notMem he,card_insert_of_notMem hn]
    omega
  have h₂ (S : Finset E) (hS : S ∈ I.powerset) :
      (insert e I).card - S.card = I.card - S.card + 1 := by
    have hc := card_le_card (mem_powerset.mp hS)
    rw [card_insert_of_notMem he]
    omega
  rw [sub_eq_add_neg,add_comm _ (-_),← sum_neg_distrib]
  congr 1
  · refine sum_congr rfl (fun S hS => ?_)
    rw [h₂ S hS,pow_succ,mul_neg_one,neg_mul]
  · refine sum_congr rfl (fun S hS => ?_)
    rw [h₁ S hS]

omit [DecidableEq E] in
theorem mixed_vanish (f : Finset E → ℂ) (h : ∀ S ⊆ I, f S = 0) :
    mixed f I = 0 :=
  sum_eq_zero fun S hS => by rw [h S (mem_powerset.mp hS),mul_zero]

omit [DecidableEq E] in
theorem mixed_sum {A : Type} (s : Finset A) (f : A → Finset E → ℂ) (I : Finset E) :
    ∑ a ∈ s, mixed (f a) I = mixed (fun T => ∑ a ∈ s, f a T) I := by
  simp only [mixed,mul_sum]
  rw [sum_comm]

def subtotal (c : Finset E → ℂ) (I T : Finset E) := ∑ S ∈ T.powerset, c (I ∪ S)

theorem subtotal_insert (c : Finset E → ℂ) (he : e ∉ T) :
    subtotal c I (insert e T) = subtotal c I T + subtotal c (insert e I) T := by
  simp only [subtotal,sum_powerset_insert he,union_insert,insert_union]

theorem subtotal_congr {c d : Finset E → ℂ} (h : ∀ S ⊆ T, c (I ∪ S) = d (I ∪ S)) :
    subtotal c I T = subtotal d I T :=
  sum_congr rfl fun S hS => h S (mem_powerset.mp hS)

theorem subtotal_eq (f : Finset E → ℂ) (hIT : Disjoint I T) :
    subtotal (mixed f) I T = mixed (fun S => f (S ∪ T)) I := by
  induction T using Finset.induction_on generalizing I with
  | empty => simp [subtotal]
  | @insert e T he ih =>
    have hi := disjoint_insert_right.mp hIT
    rw [subtotal_insert _ he,ih hi.2,ih (disjoint_insert_left.mpr ⟨he,hi.2⟩),mixed_insert _ hi.1,
      add_sub_cancel,show (fun S => f (insert e S ∪ T)) =
        (fun S => f (S ∪ insert e T)) by ext; simp [union_insert]]

theorem recover (f : Finset E → ℂ) (T : Finset E) : subtotal (mixed f) ∅ T = f T := by
  rw [subtotal_eq _ (disjoint_empty_left ..),mixed_empty,empty_union]

end Expansion
end Exciton
