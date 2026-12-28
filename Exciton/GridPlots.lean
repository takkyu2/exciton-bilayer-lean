module

public import Exciton.GridDuo
public import Exciton.GridArrows

/-! Every lattice vertex has exactly one strong component. -/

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

open Magnet Cold Embed Spread
variable {U w : ℝ} {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
  {e f : Duo d s r} {l : Lone d s r}

abbrev Plot (d : Bool) (s r : ℕ) := Bool ⊕ Duo d s r ⊕ Lone d s r

def owns (c : Full d s r) : Plot d s r → Prop
  | .inl b => c.1 = b ∧ shade s r c.2.val
  | .inr (.inl e) => inPair c e
  | .inr (.inr i) => c = i.val

omit [NeZero r] in
theorem owner_exists (h : Wide s r) (c : Full d s r) : ∃ j, owns c j := by
  by_cases hv : shade s r c.2.val
  · exact ⟨.inl c.1,rfl,hv⟩
  by_cases hl : solo d s r c.2.val
  · exact ⟨.inr (.inr ⟨c,hl⟩),rfl⟩
  obtain ⟨e,he⟩ := duo_exists h (c:=c) ⟨c.2.property,hv,hl⟩
  exact ⟨.inr (.inl e),he⟩

omit [NeZero r] in
theorem lone_unshaded (h : Wide s r) (l : Lone d s r) :
    ¬ shade s r l.val.2.val :=
  solo_buffer h l.val.2.property l.property (by simp [taxi])

omit [NeZero r] in
theorem owner_unique (h : Wide s r) {i j : Plot d s r} (hi : owns c i) (hj : owns c j) : i=j := by
  rcases i with (b|e|l) <;> rcases j with (u|f|k) <;> simp only [owns] at hi hj
  · exact congrArg _ (hi.1.symm.trans hj.1)
  · exact ((plain_pair h hj).2.1 hi.2).elim
  · subst c; exact (lone_unshaded h k hi.2).elim
  · exact ((plain_pair h hi).2.1 hj.2).elim
  · rw [duo_unique h hi hj]
  · subst c; exact ((plain_pair h hi).2.2 k.property).elim
  · subst c; exact (lone_unshaded h l hj.2).elim
  · subst c; exact ((plain_pair h hj).2.2 l.property).elim
  rw [show l=k from Subtype.ext (hi.symm.trans hj)]

def who (h : Wide s r) (a : Cell d s r) : Plot d s r :=
  (owner_exists h (unpack a)).choose

omit [NeZero r] in
theorem owns_iff (h : Wide s r) (a : Cell d s r) (j : Plot d s r) :
    owns (unpack a) j ↔ who h a = j := by
  have ht : owns (unpack a) (who h a) := (owner_exists h _).choose_spec
  exact ⟨fun he => owner_unique h ht he,fun he => he ▸ ht⟩

end Atlas

end Exciton
