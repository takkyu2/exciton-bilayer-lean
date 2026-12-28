module

public import Exciton.GridRoad

/-! Open cell edges correspond exactly to positive unit steps. -/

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

open Torus
variable {i₀ i₁ : Axis d}

variable {c c' : Full d s r} {a₀ a₁ : Cell d s r}

omit [NeZero s] [NeZero r] in
theorem level_read (c : Full d s r) (i : Axis d) : readAt (pack c) i = level c i.val :=
  read_pack c i

omit [NeZero s] [NeZero r] in
theorem open_step (i : Axis d) :
    road c c' i.val ↔
    (pack c i).val + 1 ≠ side s r i ∧ tip (pack c,i) = pack c' := by
  constructor
  · intro h
    have ht := h i.val
    rw [← level_read _ i,← level_read _ i,ite_eq_left rfl,readAt,readAt] at ht
    have hl := (pack c' i).val_lt
    have he : (pack c i).val + 1 ≠ side s r i := by omega
    refine ⟨he,?_⟩
    funext j
    apply ZMod.val_injective
    by_cases hj : j = i
    · subst j
      rw [tip_dir,Plane.plus_one_val,ite_eq_right he]
      omega
    rw [tip_ne _ hj]
    have hu := h j.val
    rw [← level_read _ j,← level_read _ j,ite_eq_right (fun eq => hj (Subtype.ext eq)),
      readAt,readAt] at hu
    omega
  rintro ⟨he,hk⟩ j
  by_cases hj : Allowed d j
  · let k : Axis d := ⟨j,hj⟩
    change level c' k.val = level c k.val + if k.val = i.val then 1 else 0
    rw [← level_read _ k,← level_read _ k,← hk,readAt,readAt]
    by_cases hki : k = i
    · rw [hki,tip_dir,Plane.plus_one_val,ite_eq_right he,ite_eq_left rfl]
      omega
    rw [tip_ne _ hki,ite_eq_right (fun eq => hki (Subtype.ext eq))]
    omega
  have hn : j ≠ i.val := by rintro rfl; exact hj i.property
  rw [ite_eq_right hn,add_zero]
  unfold Allowed at hj
  push Not at hj
  have hd : d=false := by simpa using hj.2
  simp [level,hj.1,coord,c.2.property.2.2.2.2 hd,c'.2.property.2.2.2.2 hd]

def follows (a a' : Cell d s r) (i : Axis d) : Prop :=
  (a i).val + 1 ≠ side s r i ∧ tip (a,i) = a'

omit [NeZero s] [NeZero r] in
theorem arc (i : Axis d) : follows a₀ a₁ i ↔ road (unpack a₀) (unpack a₁) i.val := by
  rw [open_step,pack_unpack,pack_unpack]
  rfl

end Atlas

end Exciton
