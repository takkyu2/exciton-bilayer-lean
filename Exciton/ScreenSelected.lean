module

public import Exciton.ScreenCollect

/-! On all exterior cells the microscopic readings transfer to a single tensor of local spin readings. -/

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
  {θ : Point N → ℂ} {L : ℕ}

variable {A B : Point N → Mat (Fock (Sites s r N))} {Y W : Point N → Mat (TreeState d r)}

def selectedBoard (s : ℕ) [NeZero s] (Q : Finset (Point N))
    (Y : Point N → Mat (TreeState d r)) : ∀ j : BlockId s r N, Mat (Register j)
  | .inl o => if o ∈ Q then Y o else 1
  | .inr _ => 1

theorem selected_insert (ho : o ∉ Q) (Y : Point N → Mat (TreeState d r)) :
    tensor (selectedBoard s (insert o Q) Y) =
      insertAt Register (spineId s r o) (Y o) * tensor (selectedBoard s Q Y) := by
  rw [insertAt,tensor_mul]
  refine congrArg tensor ?_
  funext j
  rcases j with p|⟨p,i⟩
  · by_cases he : p = o
    · subst p; simp [localize,selectedBoard,spineId,ho]
    simp [localize,selectedBoard,spineId,he]
  simp [localize,selectedBoard,spineId]

theorem selected_empty (Y : Point N → Mat (TreeState d r)) :
    tensor (selectedBoard s ∅ Y) = 1 := by
  rw [← tensor_one Register]
  refine congrArg tensor ?_
  funext j
  cases j <;> simp [selectedBoard]

namespace Reports
variable {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
variable (hA : Reports h hu hw A Y)
include hA

theorem collect_spin (Q : Finset (Point N)) :
    (building h hu hw N).MovesAs (hA.collect Q)
      ((Desk.pull (basis h hu hw N)).symm (tensor (selectedBoard s Q Y))) := by
  induction Q using Finset.induction_on with
  | empty =>
    rw [collect_empty,selected_empty,map_one]
    exact (building h hu hw N).moves_one
  | @insert o Q ho ih =>
    rw [hA.collect_insert ho,selected_insert ho,map_mul]
    exact (hA.action o).times ih

def displayAt (Q : Finset (Point N)) :=
  hA.collect Q ⊗ₖ tensor (selectedBoard s Qᶜ Y)

theorem collect_joint (Q : Finset (Point N)) :
    (building h hu hw N).Transfer (basis h hu hw N) (fullCells s r Q)
      (hA.collect univ) (hA.displayAt Q) := by
  have he : fullCells s r Qᶜ = (fullCells s r Q)ᶜ := by ext; simp
  have ho := hA.collect_based Qᶜ
  rw [he] at ho
  have hh := Transfer.split (e:=basis h hu hw N) (hA.collect_based Q) ho (hA.collect_spin Qᶜ)
  rw [← hA.collect_union disjoint_compl_right,union_compl,AlgEquiv.apply_symm_apply] at hh
  exact hh

end Reports

end Atlas

end Exciton
