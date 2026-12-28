module

public import Exciton.RimSide

/-! Only two axial contacts cross the upper face, and only the mirror core meets the opposite tree inside. -/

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

theorem axial_pair (h : Wide s r) :
    border (treeAt h b x) (treeAt h u y) (yDir d) ↔
      b=true ∧ u=false ∧ x=y ∧ ∃ v, x=endSite s r (yDir d,v) := by
  have hh := hub_min h
  rw [border_iff]
  constructor
  · intro he
    obtain ⟨⟨k,rfl⟩,⟨l,rfl⟩⟩ := first_point h (i:=yDir d) he
    have hl := he.1
    have hr := he.2.1
    have hy := he.2.2 .x (by simp [yDir])
    have hs : b=true ∧ u=false ∧ k=l := by
      cases b <;> cases u <;> cases k <;> cases l <;>
        simp [yDir,level,treeAt,across,endpoint,spine,coord,place,reach] at hl hr hy ⊢ <;> omega
    exact ⟨hs.1,hs.2.1,by rw [hs.2.2],k,rfl⟩
  rintro ⟨rfl,rfl,rfl,k,rfl⟩
  refine ⟨by simp [yDir,level,treeAt,across,endpoint,spine],
    by simp [yDir,level,treeAt,across,endpoint,spine],?_⟩
  rintro (_|_|_) hj <;> simp [yDir,level,treeAt] at hj ⊢

omit [NeZero r] in
theorem mirror_only (h : Wide s r) (i : Axis d) :
    road (treeAt h false x) (treeAt h true y) i.val ↔
    i = yDir d ∧ x ∈ (motif d).core s r ∧ x=y := by
  have hd : road (treeAt h false x) (treeAt h true y) i.val → i = yDir d := by
    intro he
    have ht := he .y
    have hx := (position_fits h x).2.1
    have hy := (position_fits h y).2.1
    by_contra hn
    rw [ite_eq_right (show Dir.y ≠ i.val from fun e => hn (Subtype.ext e.symm))] at ht
    simp [level,treeAt,across] at ht
    omega
  constructor
  · intro hi
    obtain rfl := hd hi
    exact ⟨rfl,(mirror_road h x y).mp hi⟩
  rintro ⟨rfl,he⟩
  exact (mirror_road h x y).mpr he

omit [NeZero r] in
theorem no_descent (h : Wide s r) (i : Axis d) :
    ¬road (treeAt h true x) (treeAt h false y) i.val := by
  intro he
  have ht := he .y
  have hx := (position_fits h x).2.1
  have hy := (position_fits h y).2.1
  simp [level,treeAt,across] at ht
  split at ht <;> omega

end Atlas

end Exciton
