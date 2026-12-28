module

public import Exciton.TrayCode

/-! Contacts between singletons are internal to one box. There are no contacts to either tree. -/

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

open Reservoir
variable {l' : Lone d s r} {ω : ℝ}

omit [NeZero r] in
theorem tray_same (h : Wide s r) (he : blockDist l.val l'.val = 1) : tray l = tray l' := by
  obtain ⟨⟨b,⟨p,hp⟩⟩,hl⟩ := l
  obtain ⟨⟨u,⟨q,hq⟩⟩,hk⟩ := l'
  change span b p u q = 1 at he
  change solo d s r p at hl
  change solo d s r q at hk
  have hb : b=u := by
    by_contra hn
    have ht : u = !b := by cases b <;> cases u <;> (first | rfl | contradiction)
    rw [ht] at he
    have hh := ((span_mirror hp hq).mp he).1
    have hy := (solo_clear h hp hl).2.1
    omega
  subst u
  rw [span_same] at he
  obtain ⟨hr,hr'⟩ := touching_solos hl hk he
  obtain ⟨hx,hy,hz,_⟩ := near_coords he.le
  refine Prod.ext rfl (Spot.ext (bay_contact hr.1 hr'.1 hx)
    (bay_contact hr.2.1 hr'.2.1 hy) ?_)
  cases d
  · change bay s p.z = bay s q.z
    rw [hp.2.2.2.2 rfl,hq.2.2.2.2 rfl]
  exact bay_contact (hr.2.2 rfl) (hr'.2.2 rfl) hz

omit [NeZero r] in
theorem tray_guard (h : Wide s r) (l : Lone d s r) (i : Axis d) :
    0 < (pack l.val i).val ∧ (pack l.val i).val + 1 < side s r i := by
  have hh := level_read l.val i
  have hs := side_int s r i
  have hf := solo_clear h l.val.2.property l.property
  unfold readAt at hh
  obtain ⟨j,hj⟩ := i
  cases j <;> cases he : l.val.1 <;>
    simp only [level,coord,across,he,abs_eq_max_neg,reduceCtorEq,ite_true,ite_false,Bool.false_eq_true] at hf hh hs <;> omega

omit [NeZero r] in
theorem tray_tip (h : Wide s r) (i : Axis d) (he : tip (pack l.val,i) = pack l'.val) :
    tray l = tray l' :=
  tray_same h (road_unit ((open_step i).mpr ⟨(tray_guard h l i).2.ne,he⟩))

omit [NeZero r] in
theorem tray_forest (h : Wide s r) {x : Wood d s r} (he : blockDist l.val (treeAt h b x) = 1) :
    False := by
  obtain ⟨⟨u,⟨p,hp⟩⟩,hl⟩ := l
  change span u p b (position x) = 1 at he
  change solo d s r p at hl
  by_cases hb : u=b
  · rw [hb,span_same] at he
    exact solo_buffer h hp hl he.le (mapped h (on_map x))
  have ht : b = !u := by cases b <;> cases u <;> (first | rfl | contradiction)
  rw [ht] at he
  have hh := ((span_mirror hp (position_fits h x)).mp he).1
  have hy := (solo_clear h hp hl).2.1
  omega

end Atlas

end Exciton
