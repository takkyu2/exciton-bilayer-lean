module

public import Exciton.GridPaint

/-! The central mirror plane and the exposed tree endpoints on every face. -/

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

omit [NeZero r] in
theorem plane_core (h : Wide s r) (x : Wood d s r) :
    (position x).y = 0 ↔ x ∈ (motif d).core s r := by
  rcases wood_cases x with rfl | ⟨⟨⟨i,hi⟩,b⟩,k,rfl⟩ | ⟨⟨⟨i,hi⟩,b⟩,k,rfl⟩ | ⟨⟨⟨i,hi⟩,b⟩,j,rfl⟩
  · simp [root,core,stem,position,zero]
  · cases i <;> simp [spine,above,core,stem,position,motif,axes,yDir]; omega
  · cases i <;> simp [spine,pin,core,joint,position,motif,axes,yDir]; omega
  have hm := mark_limits h j
  cases i <;> simp [budAt,leafAt,core,leaf,position]; omega

theorem endpoint (a : Arm d) : position (endSite s r a) = spine s r a (reach s r) := by
  rw [endSite,stem_pos]
  congr 1
  have := middle s r
  dsimp [reach,hub]
  omega

def coord (i : Dir) (p : Spot) : ℤ := match i with
  | .x => p.x
  | .y => p.y
  | .z => p.z

theorem rim (h : Wide s r) {i : Axis d} :
    |coord i.val (position x)| = reach s r ↔ ∃ b : Bool, x = endSite s r (i,b) := by
  have hh := hub_min h
  constructor
  · intro he
    apply (show (∃ b, position x = spine s r (i,b) (reach s r)) →
      (∃ b, x = endSite s r (i,b)) from by
        rintro ⟨b,hb⟩
        exact ⟨b,sites_unique h (hb.trans (endpoint _).symm)⟩)
    have hm := on_map x
    generalize position x = p at he hm ⊢
    obtain ⟨i,hi⟩ := i
    rcases hm with rfl|⟨⟨⟨j,hj⟩,b⟩,t,ht,ht',rfl⟩|⟨⟨⟨j,hj⟩,b⟩,l,rfl⟩
    · cases i <;> simp [coord,zero,reach] at he <;> omega
    · refine ⟨b,?_⟩
      cases i <;> cases j <;> cases b <;>
        simp [coord,spine,place,reach,abs_eq_max_neg] at he ht' ⊢ <;> omega
    have hm := mark_limits h l
    cases i <;> cases j <;> cases b <;>
      simp [coord,budAt,place,reach,abs_eq_max_neg] at he hm <;> omega
  rintro ⟨b,rfl⟩
  rw [endpoint]
  obtain ⟨i,hi⟩ := i
  cases i <;> cases b <;> simp [coord,spine,place,reach,abs_eq_max_neg] <;> omega

end Atlas

end Exciton
