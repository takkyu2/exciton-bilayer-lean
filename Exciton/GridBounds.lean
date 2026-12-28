module

public import Exciton.GridEndpoints

/-! Bounding box and nearest-neighbor realization of all internal tree edges. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas

open Grove Grove.Fan
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b u : Bool}

variable {a a' : Arm d} {k k' : Fin (len s r)} {j₀ j₁ : Fin (2*r)}
  {p q : Spot} {t v : ℤ} {x y : Wood d s r}

variable {U w : ℝ} {e f : Twig d s r}

omit [NeZero s] [NeZero r] in
theorem spine_fits (h : Wide s r) (a : Arm d) (ht : 0 ≤ t) (hv : t ≤ reach s r) :
    Fits d s r (spine s r a t) := by
  have hh := hub_min h
  obtain ⟨⟨i,hi⟩,b⟩ := a
  cases d <;> cases i <;> cases b <;> simp [Allowed,Fits,spine,place,reach,abs_eq_max_neg] at hi hv ⊢ <;> omega

omit [NeZero r] in
theorem leaf_fits (h : Wide s r) (a : Arm d) (l : Fin (2*r)) :
    Fits d s r (budAt s r a (mark s l.val)) := by
  have hh := hub_min h
  have ht := mark_limits h l
  obtain ⟨⟨i,hi⟩,b⟩ := a
  cases d <;> cases i <;> cases b <;> simp [Allowed,Fits,budAt,place,reach,abs_eq_max_neg] at hi ht ⊢ <;> omega

omit [NeZero r] in
theorem position_fits (h : Wide s r) (x : Wood d s r) : Fits d s r (position x) := by
  have hh := hub_min h
  rcases wood_cases x with rfl|⟨a,k,rfl⟩|⟨a,k,rfl⟩|⟨a,l,rfl⟩
  · simp [Fits,zero,reach]; omega
  · rw [position_above]
    exact spine_fits h a (by omega) (by unfold reach hub; omega)
  · rw [position_pin]
    exact spine_fits h a (by omega) (by unfold reach hub; omega)
  · exact leaf_fits h a l

theorem twig_unit (e : Twig d s r) (w : ℝ) :
    taxi (position ((timber d s r w).src e)) (position ((timber d s r w).dst e)) = 1 := by
  rcases e with (⟨a,k⟩|⟨a,k⟩|⟨a,l⟩)
  · change taxi (position (above a k)) (position (pin a k)) = 1
    rw [position_above,position_pin,spine_dist]; norm_num [abs_eq_max_neg]
  · change taxi (position (base a k)) (position (pin a k)) = 1
    rw [position_base,position_pin,spine_dist]; norm_num [abs_eq_max_neg]
  · change taxi (position (leafAt s a l)) (position (pin a (peg s l))) = 1
    rw [position_leaf,position_pin_leaf,bud_dist]

end Atlas

end Exciton
