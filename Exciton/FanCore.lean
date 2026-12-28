module

public import Exciton.FanExits

/-! The mirror plane and extremal sites of a pair of such trees. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Grove

open Fermi Cold Weak Magnet Virtual
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {A : Type} [Fintype A] [DecidableEq A]
    {t U a b : ℝ} {s r : ℕ} [NeZero s] [NeZero r]

namespace Fan
variable (D : Fan A) {i j : A} {k : Fin (len s r)} {l : Fin (2*r)}

abbrev Site (A : Type) (s r : ℕ) := Node (Shaft A s r) (Bud A r)
abbrev Wire (A : Type) (s r : ℕ) := Link (Shaft A s r) (Bud A r)

def core (s r : ℕ) : Finset (Site A s r) :=
by
  classical
  exact univ.filter fun x => match x with
    | .inl (.inl none) => True
    | .inl (.inl (some p)) | .inr p => D.base p.1 = none
    | .inl (.inr _) => False

def endSite (s r : ℕ) [NeZero s] [NeZero r] (i : A) : Site A s r :=
  stem (some (i,⟨len s r - 1,by have := middle s r; omega⟩))

theorem end_mem (i : A) :
    endSite (A:=A) s r i ∈ majority (Shaft A s r) (Bud A r) := stem_mem _

omit [NeZero s] [NeZero r] in
theorem core_count (hi : D.base i = none) :
    len s r ≤ (D.core s r ∩ majority (Shaft A s r) (Bud A r)).card := by
  apply le_trans (show len s r ≤ (univ : Finset (Fin (len s r))).card by simp)
  apply card_le_card_of_injOn (fun j => stem (some (i,j)))
  · exact fun j _ => mem_inter.mpr ⟨by simp [core,stem,hi],stem_mem _⟩
  intro j hj k hk he
  simpa [stem] using he

def span (A : Type) [Fintype A] (r : ℕ) : ℝ := (Fintype.card A:ℝ) * (2*r) + 1

theorem span_pos (A : Type) [Fintype A] (r : ℕ) : 0 < span A r := by
  unfold span
  positivity

omit [DecidableEq A] in
theorem span_le (hc : Fintype.card A ≤ 6) : span A r ≤ 13*r := by
  have hr := NeZero.pos r
  have he : (Fintype.card A:ℝ) ≤ 6 := by exact_mod_cast hc
  have h : (1:ℝ) ≤ r := by exact_mod_cast hr
  unfold span
  nlinarith

end Fan

end Grove

end Exciton
