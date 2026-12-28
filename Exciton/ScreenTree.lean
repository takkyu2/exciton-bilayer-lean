module

public import Exciton.ScreenPair
public import Exciton.ReadSpace

/-! Operators on a pair of trees in the microscopic space and in the register basis. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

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

variable {N : Axis d → ℕ} [∀ i, NeZero (N i)] {o o' o₀ o₁ : Point N}
    {l' : Lone d s r}

variable {v₀ v₁ : Channel s r N} {z₀ z₁ : SmallEdge d s r}
    {a₂ a₃ : Place s r N}

open Coupled
variable {i₃ i₄ : Rack d s r} {σ τ : Board s r N}

variable (h : Wide s r) (hu : 0 < U) (hw : 0 < w)

open Desk
variable (hN : ∀ i, 3 ≤ N i) (ρ : Axis d → ℝ)

variable {a₄ F : ℝ} {ζ : ℂ}

open scoped Kronecker ComplexConjugate ComplexOrder
variable {κ : ℝ}

open Layout Thermal Ribbon Expansion
variable {Q Q' : Finset (Point N)} {κ₀ : ℝ} {z : ℂ}
  {θ : BlockId s r N → ℂ} {L : ℕ}

abbrev TreeState (d : Bool) (r : ℕ) := Coupled.Pair (Fan.count (Arm d) r)

def treeIndex (o : Point N) :
    (building h hu hw N).Spin (treePlace s r o false) ×
      (building h hu hw N).Spin (treePlace s r o true) ≃ TreeState d r :=
  Equiv.prodCongr (leg d s r).symm (leg d s r).symm

def treeEmbed (o : Point N) : Mat (TreeState d r) →ₗ[ℂ] Mat (Fock (Sites s r N)) :=
  (building h hu hw N).insertPair (treePlace s r o false) (treePlace s r o true)
    (treeIndex h hu hw o)

theorem tree_based (ho : o ∈ Q) (M : Mat (TreeState d r)) :
    Based (building h hu hw N).label (fullCells s r Q) (treeEmbed h hu hw o M) :=
  (building h hu hw N).insert_based (on_board.mpr ho) (on_board.mpr ho) _ _

theorem tree_star (o : Point N) (M : Mat (TreeState d r)) :
    (treeEmbed h hu hw o M)ᴴ = treeEmbed h hu hw o Mᴴ :=
  (building h hu hw N).insert_star (by simp [treePlace]) _ _

theorem tree_value (σ : Board s r N) (o : Point N) :
    treeIndex h hu hw o (basis h hu hw N σ (treePlace s r o false),
      basis h hu hw N σ (treePlace s r o true)) = forestState σ o := by
  change ((leg d s r).symm (writeBoard h hu hw σ (treePlace s r o false)),
    (leg d s r).symm (writeBoard h hu hw σ (treePlace s r o true))) = _
  simp [write_tree,armCoord]

theorem tree_action (o : Point N) (M : Mat (TreeState d r)) :
    (building h hu hw N).MovesAs (treeEmbed h hu hw o M)
      ((Desk.pull (basis h hu hw N)).symm
        (insertAt Register (spineId s r o) M)) := by
  classical
  let D := building h hu hw N
  let a := treePlace s r o false
  let c := treePlace s r o true
  let e := treeIndex h hu hw o
  let B := M.submatrix e e
  have hn : a ≠ c := by simp [a,c,treePlace]
  have hh : Desk.pull (basis h hu hw N) (D.paired a c B) =
      insertAt Register (spineId s r o) M := by
    ext σ τ
    rw [Desk.pull_apply,Layout.pair_eval _ hn,insert_apply]
    refine if_congr (inner_fixed h hu hw σ τ o) ?_ rfl
    rw [show B = M.submatrix (treeIndex h hu hw o) (treeIndex h hu hw o) from rfl,
      Matrix.submatrix_apply,tree_value,tree_value]
    rfl
  rw [← hh,AlgEquiv.symm_apply_apply]
  exact D.paired_action hn B

end Atlas

end Exciton
