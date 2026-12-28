module

public import Exciton.GridArrows
public import Exciton.TrayModel

/-! Reversing an arbitrary subset of unoriented hops leaves the half-shift, canonical state and local ports unchanged. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas
set_option synthInstance.maxSize 512

open Torus Magnet Cold Embed Spread
variable {X E : Type} [DecidableEq X] [Fintype X] [Fintype E] {g : Net X E}
  {n : ℕ} {x y : X} {U : ℝ} {L : Finset X}
open Weak Virtual
open scoped ComplexOrder ComplexConjugate Kronecker MatrixOrder
variable {Y R : Type} [DecidableEq Y] [Fintype Y] [Fintype R] {f : Net Y R} {O' : Finset Y}
  {m : ℕ} {C : Matrix X Y ℂ}
  (a : E → Bool) (b : R → Bool)

theorem direct_drive (g : Net X E) (U : ℝ) :
    Magnet.drive (direct g a) U = Magnet.drive g U := by
  unfold Magnet.drive oneWay
  rw [conjTranspose_sum,conjTranspose_sum,← sum_add_distrib,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  cases he : a i <;> simp [direct,he,add_comm]

theorem direct_drift (g : Net X E) (U : ℝ) (n : ℕ) :
    drift (direct g a) n U 0 = drift g n U 0 := by
  unfold drift kinetic walk
  rw [conjTranspose_sum,conjTranspose_sum,← sum_add_distrib,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  cases he : a i <;> simp [direct,he,weight,add_comm]

theorem direct_half (h : Connected g U) : atHalf (direct g a) U = atHalf g U := by
  apply neg_injective
  rw [atHalf_generator (direct_connected a h).proper,atHalf_generator h.proper,direct_drive]

theorem direct_canonical (h : Connected g U) (m : ℕ) :
    H (direct g a) m U 0 0 = H g m U 0 0 := by
  rw [← atHalf_block,← atHalf_block,direct_half a h]

theorem bottom_eq {I : Type} [DecidableEq I] [Fintype I] {A B : Mat I}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (he : A=B) : bottom ha = bottom hb := by
  subst B
  rfl

theorem direct_energy (h : Connected g U) (m : ℕ) :
    groundEnergy (direct g a) m U 0 0 = groundEnergy g m U 0 0 :=
  bottom_eq _ _ (direct_canonical a h m)

theorem direct_state (h : Connected g U) (hm : m ≤ Fintype.card X) :
    (direct_connected a h).vec hm = h.vec hm := by
  apply (h.unit hm).unique h hm
  have hh := (direct_connected a h).unit hm
  refine ⟨hh.positive,hh.unit,?_⟩
  have he := hh.first
  unfold First at he
  rw [direct_energy a h,direct_canonical a h] at he
  exact he

theorem direct_port (h : Connected g U) (hl : Lᶜ.card < L.card) (x : X) :
    port (direct_connected a h) hl x = port h hl x := by
  rw [port,port,direct_state,direct_state]

end Atlas

end Exciton
