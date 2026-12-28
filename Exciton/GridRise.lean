module

public import Exciton.GridSolo

/-! How far the vertical partner moves in a regular or exceptional column. -/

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

def liftTo (p : Spot) (t : ℤ) : Spot := ⟨p.x,t,p.z⟩

@[simp] theorem y_lift : (liftTo p t).y = t := rfl
omit [NeZero s] [NeZero r] in
@[simp] theorem same_belt : belt s r (liftTo p t) ↔ belt s r p := Iff.rfl
omit [NeZero s] [NeZero r] in
@[simp] theorem same_regular : regular s r (liftTo p t) ↔ regular s r p := Iff.rfl
omit [NeZero s] [NeZero r] in
@[simp] theorem same_post : post s r (liftTo p t) ↔ post s r p := Iff.rfl

omit [NeZero s] [NeZero r] in
theorem outside (hp : Fits d s r p) (hb : ¬belt s r p) (hy : 0 < p.y) :
    vacant d s r p ↔ ¬post s r p ∧
      (regular s r p → p.y ≠ 1 ∧ p.y ≠ 4) ∧ ¬live d s p := by
  constructor
  · intro hv
    exact ⟨fun he => hv.2.1 (.inr (.inl he)),
      fun he => ⟨fun hy => hv.2.1 (.inr (.inr (.inl ⟨hy,he⟩))),
        fun hy => hv.2.2 (.inr (.inr ⟨hy,he⟩))⟩,fun he => hv.2.2 (.inl he)⟩
  rintro ⟨hn,hr,hl⟩
  refine ⟨hp,?_,?_⟩
  · rintro (⟨he,_⟩|he|⟨he,hc⟩|⟨hz,hx,_⟩)
    · omega
    · contradiction
    · exact (hr hc).1 he
    exact hb (.inl ⟨hz,by omega,by omega⟩)
  rintro (hc|⟨hz,hx,_⟩|⟨he,hc⟩)
  · contradiction
  · exact hb (.inl ⟨hz,by omega,by omega⟩)
  exact (hr hc).2 he

def chooseRise (g : Bool) (t : ℤ) :=
  if g && decide (t ≤ 4) then 5-t else jump t

open Classical in
def raised (s r : ℕ) (p : Spot) :=
  chooseRise (decide (regular s r p)) p.y

def vertical (s r : ℕ) (p : Spot) := liftTo p (raised s r p)

omit [NeZero s] [NeZero r] in
theorem up_bound (_h : Wide s r) (he : t ≤ reach s r) (ht : 0 < t) :
    0 < jump t ∧ jump t ≤ reach s r := by
  rw [jump]
  unfold reach at *
  split <;> omega

omit [NeZero s] [NeZero r] in
theorem raised_bound (h : Wide s r) (hp : vacant d s r p) (hb : ¬belt s r p)
    (hy : 0 < p.y) :
    0 < raised s r p ∧ raised s r p ≤ reach s r ∧
    |p.y-raised s r p| = 1 ∧
    (regular s r p → raised s r p ≠ 1 ∧ raised s r p ≠ 4) ∧
    raised s r (vertical s r p) = p.y := by
  classical
  have hr := ((outside hp.1 hb hy).mp hp).2.1
  have hm := hub_min h
  have he := up_bound h hp.1.2.2.1 hy
  have hd := jump_dist p.y
  have ht := jump_twice p.y
  change 0 < raised s r p ∧ raised s r p ≤ reach s r ∧
    |p.y-raised s r p| = 1 ∧ (regular s r p → raised s r p ≠ 1 ∧ raised s r p ≠ 4) ∧
    chooseRise (decide (regular s r p)) (raised s r p) = p.y
  unfold raised chooseRise
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  rw [abs_eq_max_neg] at hd
  by_cases hc : regular s r p
  · specialize hr hc
    simp only [hc,true_and,forall_const,abs_eq_max_neg]
    have hu := hp.1.2.2.1
    unfold reach at *
    unfold jump
    split_ifs <;> omega
  simp [hc,he,jump_dist]

end Atlas

end Exciton
