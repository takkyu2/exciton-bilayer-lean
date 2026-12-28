module

public import Exciton.GridTurn

/-! The lateral matching is an involution on vacant sites and has unit length. -/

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

omit [NeZero r] in
theorem belt_clear (h : Wide s r) (hp : Fits d s r p) (hz : p.z = 0) (hy : p.y ≠ 0)
    (ht : radiusOK (notch s r p.y) (offset s r p)) : vacant d s r p ∧ belt s r p := by
  have hn : ¬regular s r p := by
    intro hr
    have hh := axis_free h hr
    unfold radiusOK offset at ht
    split at ht <;> omega
  have hl : ¬live d s p := by
    intro hc
    have hh := far_hub hc.1 r
    unfold radiusOK offset at ht
    split at ht <;> omega
  rw [belt_iff]
  refine ⟨⟨hp,?_,?_⟩,hz,?_⟩
  · rintro (⟨hh,_⟩|⟨_,hh⟩|⟨_,hh⟩|⟨_,hh,he⟩)
    · contradiction
    · unfold radiusOK offset at ht
      split at ht <;> omega
    · contradiction
    unfold radiusOK offset at ht
    rw [ite_eq_left he] at ht
    omega
  · rintro (hh|⟨_,hh,he⟩|⟨_,hh⟩)
    · contradiction
    · unfold radiusOK offset at ht
      rw [ite_eq_left he] at ht
      omega
    contradiction
  unfold radiusOK offset at ht
  simp only [abs_eq_max_neg] at ht ⊢
  split at ht <;> omega

theorem signed_shift (s r : ℕ) (p : Spot) (ht : 0 < hub s r + t) :
    offset s r (shifted s r p t) = t ∧ signAt (shifted s r p t).x = signAt p.x ∧
    taxi p (shifted s r p t) = |offset s r p-t| := by
  simp only [offset,shifted,place,taxi,sub_self,abs_zero,add_zero,signAt,decide_eq_true_eq]
  split <;> simp [abs_eq_max_neg] <;> omega

omit [NeZero r] in
theorem turn_vacant (h : Wide s r) (hp : vacant d s r p) (hb : belt s r p) :
    vacant d s r (sideways s r p) ∧ belt s r (sideways s r p) ∧
    sideways s r (sideways s r p) = p ∧ taxi p (sideways s r p) = 1 := by
  obtain ⟨hz,hx,hd⟩ := (belt_iff _ _ _).mp hb
  have hy : p.y ≠ 0 := fun he => hp.2.1 (.inl ⟨he,.inr hz⟩)
  obtain ⟨hv,he,hu⟩ := turn_lemma (guard_turn hp hb)
  generalize hvdef : turn (notch s r p.y) (offset s r p) = v at hv he hu
  have hh := hub_min h
  have vv : -4 ≤ v ∧ v ≤ 4 := by
    unfold radiusOK at hv
    split at hv <;> omega
  obtain ⟨ho,hs,ht⟩ := signed_shift s r p (t:=v) (by omega)
  have hf : Fits d s r (shifted s r p v) := by
    refine ⟨?_,hp.1.2⟩
    unfold offset at ho
    unfold reach
    omega
  have hl := belt_clear h hf hz hy (by rw [ho]; exact hv)
  rw [sideways]
  rw [hvdef]
  refine ⟨hl.1,hl.2,?_,ht.trans hu⟩
  rw [sideways,ho]
  change shifted s r (shifted s r p v) (turn (notch s r p.y) v) = p
  rw [he,shifted,hs,offset,show hub s r + (|p.x|-hub s r) = |p.x| by omega,sign_radius]
  exact Spot.ext rfl rfl rfl

end Atlas

end Exciton
