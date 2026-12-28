module

public import Exciton.RimMatrix

/-! Color and multiplicity on every inner and outer tree contact, including empty pairs. -/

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

open Fermi Virtual

abbrev large (d : Bool) (s r : ℕ) :=
  majority (Shaft (Arm d) s r) (Bud (Arm d) r)

theorem wins (d : Bool) (s r : ℕ) :
    (large d s r)ᶜ.card < (large d s r).card := majority_wins _ _

def acrossFace (b u : Bool) (i : Axis d) : Prop :=
  if i.val = .y then b=true ∧ u=false else b=u

theorem visible (h : Wide s r) {i : Axis d} (ha : acrossFace b u i) :
    links h b u i =
      Matrix.single (endSite s r (i,true)) (endSite s r (i,false)) 1 ∨
    links h b u i =
      doubleTip (endSite s r (i,true)) (endSite s r (i,false)) := by
  unfold acrossFace at ha
  split at ha
  next he =>
    obtain ⟨rfl,rfl⟩ := ha
    rw [show i=yDir d from Subtype.ext he]
    exact .inr (axial_eq h d)
  next he =>
    subst u
    exact .inl (lateral_eq h b he)

theorem other_face (h : Wide s r) {i : Axis d} (ha : ¬acrossFace b u i) :
    links h b u i = 0 := by
  ext x y
  rw [links,Matrix.of_apply,Matrix.zero_apply,ite_eq_right]
  intro he
  apply ha
  unfold acrossFace
  split
  next hh =>
    rw [show i=yDir d from Subtype.ext hh] at he
    exact ⟨((axial_pair h).mp he).1,((axial_pair h).mp he).2.1⟩
  next hh => exact ((side_pair h hh).mp he).1

theorem aligned_outer (h : Wide s r) (b u : Bool) (i : Axis d) :
    Aligned (large d s r) (large d s r) (links h b u i) 1 := by
  by_cases he : acrossFace b u i
  · rcases visible h he with hf|hf
    · rw [hf]
      exact aligned_single (end_mem _) (end_mem _)
    rw [hf]
    exact double_align _ _ _
  rw [other_face h he]
  exact ⟨fun x y => by simp,fun x y he => (he rfl).elim,one_mul _⟩

omit [NeZero r] in
theorem aligned_inner (h : Wide s r) (d : Bool) :
    Aligned (large d s r) (large d s r) (mirror h d) 1 := by
  rw [mirror_eq]
  exact diagonal_ok _ _

end Atlas

end Exciton
