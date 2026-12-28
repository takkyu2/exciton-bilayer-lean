module

public import Exciton.GridPairs

/-! The nearest-neighbor graph induced by either embedded tree is exactly its prescribed net. -/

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

def MapOf (d : Bool) (s r : ℕ) (p : Spot) :=
    p = zero ∨ (∃ a : Arm d, ∃ t : ℤ, 0 < t ∧ t ≤ reach s r ∧ p = spine s r a t) ∨
      ∃ a : Arm d, ∃ l : Fin (2*r), p = budAt s r a (mark s l.val)

omit [NeZero s] [NeZero r] in
theorem on_map (x : Wood d s r) : MapOf d s r (position x) := by
  rcases wood_cases x with rfl|⟨a,k,rfl⟩|⟨a,k,rfl⟩|⟨a,l,rfl⟩
  · exact .inl rfl
  · exact .inr (.inl ⟨a,2*(k.val:ℤ)+2,by omega,by unfold reach hub; omega,rfl⟩)
  · exact .inr (.inl ⟨a,2*(k.val:ℤ)+1,by omega,by unfold reach hub; omega,rfl⟩)
  · exact .inr (.inr ⟨a,l,rfl⟩)

theorem on_ray (_h : Wide s r) (ht : 0 < t) (he : t ≤ reach s r) (a : Arm d) :
    ∃ x : Wood d s r, position x = spine s r a t := by
  have hh := by_line (s:=s) (r:=r) (t:=t-1) a (by omega) (by omega)
  rw [sub_add_cancel] at hh
  rcases hh with ⟨e,_,he⟩ | ⟨e,he,_⟩
  · exact ⟨_,he⟩
  · exact ⟨_,he⟩

theorem map_iff (h : Wide s r) (p : Spot) :
    MapOf d s r p ↔ ∃ x : Wood d s r, position x = p := by
  refine ⟨fun hh => ?_,by rintro ⟨x,rfl⟩; exact on_map x⟩
  rcases hh with rfl|⟨a,t,ht,he,rfl⟩|⟨a,l,rfl⟩
  · exact ⟨root d s r,rfl⟩
  · exact on_ray h ht he _
  exact ⟨leafAt s a l,rfl⟩

theorem root_touch (h : Wide s r) (ht : 0 < t) (he : taxi zero (spine s r a t) = 1) :
    Touch d s r zero (spine s r a t) := by
  obtain ⟨hx,rfl⟩ := root_near h ht he.le
  have hh : spine s r a 0 = zero := by
    obtain ⟨⟨i,hi⟩,b⟩ := a
    cases i <;> simp [spine,place,zero] at hx ⊢
  rw [← hh]
  exact by_root h _

theorem induced (h : Wide s r) (hp : MapOf d s r p) (hq : MapOf d s r q)
    (he : taxi p q = 1) : Touch d s r p q := by
  have hr := (taxi_comm q p).trans he
  rcases hp with rfl|⟨a,t,ht,hu,rfl⟩|⟨a,i,rfl⟩ <;>
    rcases hq with rfl|⟨a',v,hv,hk,rfl⟩|⟨a',j,rfl⟩
  · simp [taxi] at he
  · exact root_touch h hv he
  · exact ((root_bud h a' j).ne he.symm).elim
  · exact (root_touch h ht hr).symm
  · rcases spine_near h ht hv he.le with rfl|hh|hh
    · rw [spine_dist,abs_eq_max_neg] at he
      rcases (show v=t+1 ∨ t=v+1 by omega) with rfl|rfl
      · exact by_line _ ht.le hk
      exact (by_line _ hv.le hu).symm
    · exact socket_touch h hh
    exact (socket_touch h hh).symm
  · obtain ⟨rfl,rfl⟩ := pin_only h ht hr.le
    exact (by_bud ..).symm
  · exact ((root_bud h a i).ne hr.symm).elim
  · obtain ⟨rfl,rfl⟩ := pin_only h hv he.le
    exact by_bud ..
  · obtain ⟨rfl,rfl⟩ := bud_near h he.le
    simp [taxi] at he

end Atlas

end Exciton
