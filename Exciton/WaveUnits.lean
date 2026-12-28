module

public import Exciton.FrameUnits
public import Exciton.ShadeMatch

/-! Matrix units of a local low band have equal counts in both species on both sides. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y Z E R : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype E] [Fintype R]
    {p : X → Z} {q : Y → Z} {x x' : X} {y y' : Y} {z z' : Z}
    {g : Net X E} {f : Net Y R} {m n : ℕ} {U γ : ℝ}
    {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}
variable {e : X ⊕ Y ≃ Z} {M : Change X Y Z}

variable {δ θ : ℝ} {N : Major X Y} {s : X ⊕ Y → Z}
variable {V W S T : View X Z} {A : Mat (Fock X)} {B : Mat (Fock Z)}
variable {K K' : Change X Y Z} {D : Mat (Fock Y)}
variable {F : Matrix (Both X Y) (Fock Z) ℂ}

abbrev atom (h : Connected g U) {L : Finset X} (i j : Magnet.Band L) :=
  unitAt (frame h L) i j

theorem frame_support (h : Connected g U) {i : Magnet.Band L} {r : Fock X}
    (he : frame h L r i ≠ 0) : counts r = (i.val,i.val) :=
  Classical.byContradiction fun hn => he (slot_orthogonal _ _ hn)

theorem atom_support (h : Connected g U) (i j : Magnet.Band L) {s r : Fock X}
    (he : atom h i j s r ≠ 0) : counts s = (i.val,i.val) ∧ counts r = (j.val,j.val) := by
  rw [atom,unit_entry] at he
  exact ⟨frame_support h (left_ne_zero_of_mul he),
    frame_support h (by simpa using right_ne_zero_of_mul he)⟩

theorem atom_matched (h : Connected g U) (i j : Magnet.Band L) :
    Matched (atom h i j) := by
  intro s r he
  obtain ⟨ha,hb⟩ := atom_support h i j he
  obtain ⟨hc,hd⟩ := Prod.mk.inj ha
  obtain ⟨hf,hg⟩ := Prod.mk.inj hb
  exact ⟨hc.trans hd.symm,hf.trans hg.symm⟩

theorem atom_counts (h : Connected g U) (i : Magnet.Band L) :
    Conserves counts (atom h i i) := by
  intro s r he
  obtain ⟨ha,hb⟩ := atom_support h i i he
  exact ha.trans hb.symm

theorem atom_lace (h : Connected g U) (k : Connected f U) (i j : Magnet.Band L × Magnet.Band O') :
    unitAt (productFrame h k L O') i j = lace (atom h i.1 j.1) (atom k i.2 j.2) := by
  ext a b
  simp only [unit_entry,productFrame,lace,atom,Matrix.submatrix_apply,kroneckerMap_apply,
    Equiv.refl_apply,map_mul]
  ring


end Embed

end Exciton
