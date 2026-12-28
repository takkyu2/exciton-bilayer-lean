module

public import Exciton.TrayModel

/-! Integer endpoint conditions for every contact across a cell boundary. -/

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

def border (c c' : Full d s r) (i : Axis d) :=
  (pack c i).val + 1 = side s r i ∧ tip (pack c,i) = pack c'

def outer (c c' : Full d s r) (i : Dir) :=
  level c i = reach s r + (if i = .y then 1 else 0) ∧ level c' i = -reach s r ∧
  ∀ j, j ≠ i → level c j = level c' j

omit [NeZero s] [NeZero r] in
theorem no_z (hj : ¬Allowed d .z) : level c .z = 0 :=
  c.2.property.2.2.2.2 (by cases d <;> simp_all [Allowed])

omit [NeZero s] [NeZero r] in
theorem border_iff (i : Axis d) : border c c' i ↔ outer c c' i.val := by
  have hh := level_read c i
  have hk := level_read c' i
  have hs := side_int s r i
  unfold readAt at hh hk
  constructor
  · rintro ⟨hi,hv⟩
    have hz : (pack c' i).val = 0 := by
      rw [← hv,tip_dir,Plane.plus_one_val,ite_eq_left hi]
    refine ⟨by omega,by omega,?_⟩
    intro j hj
    by_cases ha : Allowed d j
    · rw [← show readAt (pack c) ⟨j,ha⟩ = level c j from level_read c _,
        ← show readAt (pack c') ⟨j,ha⟩ = level c' j from level_read c' _,← hv,readAt,readAt,
        tip_ne _ (show (⟨j,ha⟩ : Axis d) ≠ i from fun h => hj (congrArg Subtype.val h))]
    have hz : j = .z := by by_contra he; exact ha (.inl he)
    subst j; rw [no_z ha,no_z ha]
  rintro ⟨h₁,h₂,h₃⟩
  have he : (pack c i).val + 1 = side s r i := by omega
  refine ⟨he,?_⟩
  apply cell_equal
  intro j
  by_cases hj : j=i
  · subst j
    rw [readAt,tip_dir,Plane.plus_one_val,ite_eq_left he,level_read,h₂]
    simp
  have ht := h₃ j.val (fun he => hj (Subtype.ext he))
  rw [← level_read _ j,← level_read _ j,readAt,readAt] at ht
  rw [readAt,readAt,tip_ne _ hj]
  exact ht

end Atlas

end Exciton
