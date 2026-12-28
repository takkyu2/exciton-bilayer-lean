module

public import Exciton.GridInjective

/-! Every unit interval along a spine, at an attachment or to a leaf is realized by a tree edge. -/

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

abbrev woodEdge (d : Bool) (s r : ℕ) [NeZero s] [NeZero r] := timber d s r 1

def Forward (d : Bool) (s r : ℕ) [NeZero s] [NeZero r] (p q : Spot) :=
  ∃ e : Twig d s r, position ((woodEdge d s r).src e) = p ∧
    position ((woodEdge d s r).dst e) = q

def Touch (d : Bool) (s r : ℕ) [NeZero s] [NeZero r] (p q : Spot) :=
  Forward d s r p q ∨ Forward d s r q p

theorem Touch.symm (hh : Touch d s r p q) : Touch d s r q p := Or.symm hh

theorem by_bud (a : Arm d) (l : Fin (2*r)) :
    Touch d s r (budAt s r a (mark s l.val)) (spine s r a (mark s l.val)) :=
  .inl ⟨.inr (.inr (a,l)),rfl, position_pin_leaf a l⟩

theorem by_root (h : Wide s r) (a : Arm d) :
    Touch d s r (spine s r a 0) (spine s r a 1) := by
  let k : Fin (len s r) := ⟨0,by have hh := hub_min h; unfold hub at hh; omega⟩
  refine .inl ⟨.inr (.inl (a,k)),?_,?_⟩
  · change position (base a k) = _
    simp [k]
  change position (pin a k) = _
  simp [k]

theorem socket_touch (h : Wide s r) (hs : Socket s r a t a' v) :
    Touch d s r (spine s r a t) (spine s r a' v) := by
  obtain ⟨hx,rfl,hy,hb,rfl⟩ := hs
  rw [show spine s r a (hub s r) = spine s r a' 0 by simp [spine,hx,hy,hb]]
  exact by_root h _

theorem by_line (a : Arm d) (ht : 0 ≤ t) (he : t+1 ≤ reach s r) :
    Touch d s r (spine s r a t) (spine s r a (t+1)) := by
  unfold reach hub at he
  let k : Fin (len s r) := ⟨t.toNat/2,by omega⟩
  have hk : (k.val:ℤ) = t/2 := by dsimp [k]; omega
  rcases (show t=2*(k.val:ℤ) ∨ t=2*(k.val:ℤ)+1 by omega) with h|h
  · refine .inl ⟨.inr (.inl (a,k)),?_,?_⟩
    · change position (base a k) = _
      rw [position_base,h]
    change position (pin a k) = _
    rw [position_pin,h]
  refine .inr ⟨.inl (a,k),?_,?_⟩
  · change position (above a k) = _
    rw [position_above,show t+1 = 2*(k.val:ℤ)+2 by omega]
  change position (pin a k) = _
  rw [position_pin,h]

end Atlas

end Exciton
