module

public import Exciton.CoupledRows

/-! A cyclic change of base point places the full heat to the left of all real-time insertions. -/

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

variable [DecidableEq ι] {l : List ι} {i : ι}

structure Whole (l : List ι) : Prop where
  once : l.Nodup
  all : ∀ i, i ∈ l

theorem Whole.full (h : Whole l) : l.toFinset = univ :=
  eq_univ_of_forall fun i => List.mem_toFinset.mpr (h.all i)

theorem Whole.size (h : Whole l) : l.length = Fintype.card ι := by
  rw [← List.toFinset_card_of_nodup h.once,h.full,card_univ]

omit [Fintype ι] [DecidableEq ι] in
theorem Whole.rolled {a d : List ι} (h : Whole (a ++ i :: d)) : Whole (d ++ (a ++ [i])) := by
  have he : (a ++ i :: d).Perm (d ++ (a ++ [i])) := by
    have hh : a ++ i :: d = (a ++ [i]) ++ d := by simp
    rw [hh]
    exact List.perm_append_comm
  exact ⟨he.nodup h.once, fun j => he.mem_iff.mp (h.all j)⟩

omit [Fintype ι] in
theorem row_away (H : Mat I) (L : ι → Mat I) (hn : i ∉ l) (y : ι → ℝ) :
    row H L (assemble (corner i) y) l = row H L (assemble 0 y) l := by
  unfold row
  congr 1
  refine List.map_congr_left (fun j hj => ?_)
  have he : j ≠ i := fun h => hn (h ▸ hj)
  simp [assemble,corner,he]

omit [Fintype ι] in
theorem row_corner (H : Mat I) (L : ι → Mat I) (i : ι) (h : Whole l) (y : ι → ℝ) :
    ∃ d : List ι, Whole d ∧
    (row H L (assemble (corner i) y) l).trace = (exp H * row H L (assemble 0 y) d).trace := by
  obtain ⟨a,d,rfl⟩ := List.append_of_mem (h.all i)
  refine ⟨d ++ (a ++ [i]),h.rolled,?_⟩
  have hh := List.nodup_append.mp h.once
  have h₁ : i ∉ a := fun hi => hh.2.2 _ hi _ List.mem_cons_self rfl
  have h₂ : i ∉ d := (List.nodup_cons.mp hh.2.1).1
  have he : assemble (corner i) y i = assemble 0 y i + 1 := by simp [assemble,corner,add_comm]
  rw [row_append,row_cons,row_away H L h₁,row_away H L h₂,he,evol_add,evol_one,
    row_append,row_append,row_cons,show row H L (assemble 0 y) [] = 1 by simp [row]]
  simp only [Matrix.mul_one,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (row H L _ a),← Matrix.mul_assoc (row H L _ a * L i),
    trace_mul_comm]
  simp only [Matrix.mul_assoc]

end Coupled

end Exciton
