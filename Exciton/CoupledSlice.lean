module

public import Exciton.CoupledEdgeTrace

/-! The heat at a corner separates two real-time words without changing the marked time slice. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Coupled

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {n k m : ℕ} {t s b c u : ℝ} {z w : ℂ}

open Thermal Defect
variable {v g : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I]
  {A B D H P Q V : Mat I} {r a : ℝ}

variable {κ ε : ℝ}
open Fermi

variable {ι : Type} [Fintype ι] {τ σ y : ι → ℝ} {F : (ι → ℂ) → ℂ}

variable [DecidableEq ι] {l : List ι} {x : ι → Letter}

omit [DecidableEq ι] in
theorem slice_regular [Nonempty I] (h : H.IsHermitian) (L : ι → Mat I) (l : List ι)
    (B : Mat I) (w : ℂ) : Regular (fun x => (B * row H L x l).trace - w) := by
  let T := (traceLinearMap I ℂ ℂ).toContinuousLinearMap
  constructor
  · intro τ σ y
    exact (T.differentiable.comp ((differentiable_const B).mul
      (row_smooth H L l τ σ y))).sub (differentiable_const _)
  intro τ σ y hτ hσ
  refine ⟨‖T‖*(‖B‖*rowPrice H L l)+‖w‖,fun z h₀ h₁ => ?_⟩
  exact (norm_sub_le ..).trans (add_le_add_left ((T.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((norm_mul_le ..).trans
      (mul_le_mul_of_nonneg_left (row_norm h L l hτ hσ y h₀ h₁) (norm_nonneg _))) (norm_nonneg _))) _)

def note (x : ι → Letter) (y : ι → ℝ) (l : List ι) : List Moment :=
  l.map fun j => (x j,y j)

omit [Fintype ι] [DecidableEq ι] in
theorem row_raw (n : ℕ) (v g κ : ℝ) (x : ι → Letter) (y : ι → ℝ) (l : List ι) :
    row (gas n v g) (fun i => (x i).value n κ) (assemble 0 y) l =
      raw n v g κ (note x y l) := by simp [raw,row,note,Function.comp_def,assemble]

omit [Fintype ι] in
theorem slice_corner (n : ℕ) (v g κ : ℝ) (x : ι → Letter) (i : ι) (h : Whole l) (y : ι → ℝ) :
    ∃ a d : List Moment, note x y l = a ++ d ∧
    row (gas n v g) (fun i => (x i).value n κ) (assemble (corner i) y) l =
      raw n v g κ a * exp (gas n v g) * raw n v g κ d := by
  obtain ⟨a,d,rfl⟩ := List.append_of_mem (h.all i)
  refine ⟨note x y (a++[i]),note x y d, by simp [note],?_⟩
  have hh := List.nodup_append.mp h.once
  have h₁ : i ∉ a := fun hi => hh.2.2 _ hi _ List.mem_cons_self rfl
  have h₂ : i ∉ d := (List.nodup_cons.mp hh.2.1).1
  have he : assemble (corner i) y i = assemble 0 y i + 1 := by simp [assemble,corner,add_comm]
  rw [← row_raw,← row_raw,row_append,row_cons,row_away _ _ h₁,row_away _ _ h₂,he,
      evol_add,evol_one,row_append,row_cons]
  simp [row,Matrix.mul_assoc]

end Coupled

end Exciton
