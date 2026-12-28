module

public import Exciton.GridTurned
public import Exciton.GridRise

/-! An explicit perfect matching outside the trees and the designated singletons. -/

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

omit [NeZero s] [NeZero r] in
theorem rise_vacant (h : Wide s r) (hp : vacant d s r p) (hb : ¬belt s r p)
    (hy : 0 < p.y) :
    vacant d s r (vertical s r p) ∧ ¬belt s r (vertical s r p) ∧
    (vertical s r p).y ≠ 0 ∧ vertical s r (vertical s r p) = p ∧
    taxi p (vertical s r p) = 1 := by
  obtain ⟨hn,_,hl⟩ := (outside hp.1 hb hy).mp hp
  obtain ⟨hs,he,hd,hr,hu⟩ := raised_bound h hp hb hy
  have hf : Fits d s r (vertical s r p) := ⟨hp.1.1,hs.le,he,hp.1.2.2.2⟩
  refine ⟨(outside hf hb hs).mpr ⟨hn,hr,?_⟩,hb,hs.ne',?_,?_⟩
  · intro hc
    have hm : inner s (raised s r p) := hc.2.1
    unfold raised chooseRise at hm
    split at hm
    next hh =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
      have hx := far_axis hm
      rw [abs_eq_max_neg] at hx
      omega
    exact hl ⟨hc.1,jump_inner.mp hm,hc.2.2⟩
  · rw [vertical,hu]
    exact Spot.ext rfl rfl rfl
  simpa [taxi,vertical,liftTo] using hd

def across (b : Bool) (p : Spot) : ℤ := if b then p.y+1 else -p.y
def span (b : Bool) (p : Spot) (u : Bool) (q : Spot) :=
  |p.x-q.x| + |across b p - across u q| + |p.z-q.z|

@[simp] theorem span_same (b : Bool) (p q : Spot) : span b p b q = taxi p q := by
  unfold span taxi across
  cases b <;> simp [abs_eq_max_neg]; omega

omit [NeZero s] [NeZero r] in
theorem span_mirror (hp : Fits d s r p) (hq : Fits d s r q) :
    span b p (!b) q = 1 ↔ p.y = 0 ∧ p = q := by
  have hy := hp.2.1
  have hz := hq.2.1
  constructor
  · intro he
    refine ⟨?_,Spot.ext ?_ ?_ ?_⟩ <;>
      cases b <;> simp [span,across,abs_eq_max_neg] at he <;> omega
  rintro ⟨he,rfl⟩
  cases b <;> simp [span,across,he]

open Classical in
def mate (s r : ℕ) (b : Bool) (p : Spot) : Bool × Spot :=
  if belt s r p then (b,sideways s r p)
  else if p.y = 0 then (!b,p)
  else (b,vertical s r p)

omit [NeZero r] in
theorem matching (h : Wide s r) (b : Bool) (hp : vacant d s r p) :
    let c := mate s r b p
    vacant d s r c.2 ∧ mate s r c.1 c.2 = (b,p) ∧ span b p c.1 c.2 = 1 := by
  by_cases hb : belt s r p
  · obtain ⟨hf,hb',he,ht⟩ := turn_vacant h hp hb
    simp [mate,hb,hf,hb',he,ht]
  by_cases hy : p.y=0
  · have hs := (span_mirror (b:=b) hp.1 hp.1).mpr ⟨hy,rfl⟩
    simp [mate,hb,hy,hp,hs]
  obtain ⟨hf,hb',hy',he,ht⟩ := rise_vacant h hp hb (lt_of_le_of_ne hp.1.2.1 (Ne.symm hy))
  simp [mate,hb,hy,hf,hb',hy',he,ht]

end Atlas

end Exciton
