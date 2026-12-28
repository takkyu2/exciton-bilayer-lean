module

public import Exciton.GridSpines
public import Exciton.GridBuds

/-! Both ends of each twig in integer coordinates, with the parent of a branch at its midpoint. -/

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

abbrev rods (d : Bool) (s r : ℕ) [NeZero s] [NeZero r] :=
  (motif d).tree s r
abbrev timber (d : Bool) (s r : ℕ) [NeZero s] [NeZero r] (t : ℝ) :=
  (rods d s r).net t

def root (d : Bool) (s r : ℕ) : Wood d s r := stem none
def above (a : Arm d) (k : Fin (len s r)) : Wood d s r := stem (some (a,k))
def pin (a : Arm d) (k : Fin (len s r)) : Wood d s r := joint (a,k)
def base (a : Arm d) (k : Fin (len s r)) : Wood d s r := stem ((rods d s r).parent (a,k))
def leafAt (s : ℕ) (a : Arm d) (j : Fin (2*r)) : Wood d s r := leaf (a,j)

omit [NeZero s] [NeZero r] in
@[simp] theorem position_root : position (root d s r) = zero := rfl
omit [NeZero s] [NeZero r] in
@[simp] theorem position_above : position (above a k) = spine s r a (2*(k.val:ℤ)+2) := rfl
omit [NeZero s] [NeZero r] in
@[simp] theorem position_pin : position (pin a k) = spine s r a (2*(k.val:ℤ)+1) := rfl
omit [NeZero s] [NeZero r] in
@[simp] theorem position_leaf : position (leafAt s a j₀) = budAt s r a (mark s j₀.val) := rfl

omit [NeZero r] in
theorem position_pin_leaf (a : Arm d) (l : Fin (2*r)) :
    position (pin a (peg s l)) = spine s r a (mark s l.val) := by
  rw [position_pin,mark]
  congr 1
  have hh := peg_eq (s:=s) l
  omega

@[simp] theorem position_base : position (base a k) = spine s r a (2*(k.val:ℤ)) := by
  have hc := center_eq (s:=s) (r:=r)
  have he : 2*((center s r).val:ℤ)+2 = hub s r := by
    have ht := end_eq s r
    omega
  by_cases hk : k.val = 0
  · simp only [base,rods,tree,Fan.parent,dite_eq_left hk]
    obtain ⟨⟨i,hi⟩,b⟩ := a
    cases i <;> simp [origin,motif,axes,xDir,yDir,stem,position,Option.map,
      spine,zero,place,hk,he]
  simp only [base,rods,tree,Fan.parent,dite_eq_right hk]
  rw [stem_pos]
  congr 1
  dsimp
  omega

omit [NeZero s] [NeZero r] in
theorem wood_cases (x : Wood d s r) :
    x=root d s r ∨ (∃ a k, x=above a k) ∨ (∃ a k, x=pin a k) ∨ ∃ a j, x=leafAt s a j := by
  rcases x with ((u|⟨a,l⟩)|⟨a,k⟩)
  · rcases u with _|⟨a,k⟩
    · exact .inl rfl
    exact .inr (.inl ⟨a,k,rfl⟩)
  · exact .inr (.inr (.inr ⟨a,l,rfl⟩))
  exact .inr (.inr (.inl ⟨a,k,rfl⟩))

end Atlas

end Exciton
