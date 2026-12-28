module

public import Exciton.SeaCanonical
public import Exciton.JointFrame

/-! Fixed one-species number projectors commute with the free spectral projection. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Fermi

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {X I J E : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype E] {g : Net X E} {L : Finset X}
    {x y z : X} {U t b γ a : ℝ} {A B C P : Mat I} {K M N : Mat (Finset X)} {H : Mat (Fock X)}

open Thermal
variable {m n k : ℕ} {D : Mat (Fock X)}

variable {Y R : Type} [Fintype Y] [DecidableEq Y] [Fintype R]
    {f : Net Y R} {O' : Finset Y} {C B' : Matrix X Y ℂ} {Q : Mat (Both X Y)}


def line (X : Type) [DecidableEq X] (m : ℕ) : Mat (Finset X) :=
  diagonal fun i => if i.card = m then 1 else 0

theorem line_cut (X : Type) [Fintype X] [DecidableEq X] (m : ℕ) : Cut (line X m) := by
  constructor
  · rw [IsHermitian,line,diagonal_conjTranspose]
    congr 1
    funext i
    simp
  rw [line,diagonal_mul_diagonal]
  congr 1
  funext i
  simp

theorem line_dock (X : Type) [Fintype X] [DecidableEq X] (m : ℕ) :
    line X m * dock m = dock m := by
  ext i j
  rw [line,diagonal_mul]
  by_cases hi : i = j.val
  · simp [hi,j.property]
  simp [dock,hi]

theorem mass_line (X : Type) [Fintype X] [DecidableEq X] (m : ℕ) :
    Magnet.mass X * line X m = (m:ℝ) • line X m := by
  ext i j
  rw [mass_diag,line,diagonal_mul]
  by_cases hi : i.card = m <;> simp [Matrix.diagonal_apply,hi,Complex.real_smul]

theorem occupied_diag (g : Net X E) (w : ℕ → ℂ) :
    Commute (occupied g) (diagonal fun s : Finset X => w s.card) := by
  apply sea_comm
  have hh (x y : X) : Conserves Finset.card (singleHop x y) := fun _ _ => singleHop_preserves
  have ht : Conserves Finset.card (oneWay g) := Conserves.sum fun _ => (hh _ _).smul _
  have h : Conserves Finset.card (kinetic g) := (ht.add ht.adj).neg
  show _ * _ = _ * _
  ext i j
  rw [mul_diagonal,diagonal_mul,mul_comm]
  by_cases he : kinetic g i j = 0
  · simp [he]
  rw [h i j he]

theorem occupied_line (g : Net X E) (m : ℕ) :
    Commute (occupied g) (line X m) := occupied_diag g (fun i => if i = m then 1 else 0)

theorem occupied_parity (g : Net X E) : Commute (occupied g) (parity X) :=
  occupied_diag g (fun i => (-1:ℂ)^i)

def packed (g : Net X E) (m : ℕ) := occupied g * line X m

theorem packed_cut (g : Net X E) (m : ℕ) : Cut (packed g m) :=
  (occupied_cut g).joint (line_cut X m) (occupied_line g m)

theorem occupied_pack (g : Net X E) (m : ℕ) : occupied g * packed g m = packed g m := by
  rw [packed,← Matrix.mul_assoc,(occupied_cut g).square]

theorem mass_pack (g : Net X E) (m : ℕ) : Magnet.mass X * packed g m = (m:ℝ) • packed g m := by
  rw [packed,(occupied_line g m).eq,← Matrix.mul_assoc,mass_line,Matrix.smul_mul]

end Fermi

end Exciton
