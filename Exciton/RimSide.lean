module

public import Exciton.RimOrder

/-! On every transverse face each tree has precisely one contact with its own translate. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas
set_option synthInstance.maxSize 512

open Grove Grove.Fan
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b u : Bool}

variable {a a' : Arm d} {k k' : Fin (len s r)} {j₀ j₁ : Fin (2*r)}
  {p q : Spot} {t v : ℤ} {x y : Wood d s r}

open Torus
variable {i₀ i₁ : Axis d}

variable {c c' : Full d s r} {a₀ a₁ : Cell d s r}

open Magnet Cold Embed Spread
variable {U w : ℝ} {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
  {e f : Duo d s r} {l : Lone d s r}

variable {m n : Twig d s r} {j₁' : Plot d s r}

variable {i₂ : Axis d}

theorem first_point (h : Wide s r) {i : Axis d}
    (he : outer (treeAt h b x) (treeAt h u y) i.val) :
    (∃ z, x = endSite s r (i,z)) ∧ (∃ z, y = endSite s r (i,z)) := by
  have hh := hub_min h
  have hl := he.1
  have hr := he.2.1
  have hx := (position_fits h x).2.1
  have hy := (position_fits h y).2.1
  rw [← rim h,← rim h]
  obtain ⟨i,hi⟩ := i
  cases i <;> cases b <;> cases u <;>
    simp [level,treeAt,across,coord,reach,abs_eq_max_neg] at hl hr ⊢ <;> omega

set_option maxHeartbeats 800000 in
theorem side_pair (h : Wide s r) {i : Axis d} (hi : i.val ≠ .y) :
    border (treeAt h b x) (treeAt h u y) i ↔
      b=u ∧ x=endSite s r (i,true) ∧ y=endSite s r (i,false) := by
  have hh := hub_min h
  rw [border_iff]
  constructor
  · intro he
    obtain ⟨⟨k,rfl⟩,⟨l,rfl⟩⟩ := first_point h he
    have hl := he.1
    have hr := he.2.1
    have hy := he.2.2 .y hi.symm
    have hs : b=u ∧ k=true ∧ l=false := by
      obtain ⟨i,he'⟩ := i
      cases i <;> simp at hi
      all_goals
        cases b <;> cases u <;> cases k <;> cases l <;>
          simp [level,treeAt,across,endpoint,spine,coord,place,reach] at hl hr hy ⊢ <;> omega
    rw [hs.1,hs.2.1,hs.2.2]
    exact ⟨rfl,rfl,rfl⟩
  rintro ⟨rfl,rfl,rfl⟩
  obtain ⟨i,he'⟩ := i
  cases i <;> simp at hi
  all_goals
    refine ⟨by simp [level,treeAt,endpoint,spine,coord,place],
      by simp [level,treeAt,endpoint,spine,coord,place],?_⟩
    rintro (_|_|_) hj <;> simp [level,treeAt,endpoint,spine,coord,place,across] at hj ⊢

end Atlas

end Exciton
