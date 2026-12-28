module

public import Exciton.CoupledSlice
public import Exciton.CoupledSliceCost

/-! Harmonic approximation for an open word against any bounded matrix, uniformly in the heat times. -/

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

def degreeOf (x : ι → Letter) : ℤ := ∑ i, (x i).charge
def gainOf (v κ : ℝ) (x : ι → Letter) : ℝ := ∏ i, (x i).signal v κ

def string (n : ℕ) (v g κ : ℝ) (x : ι → Letter) (l : List ι) (u : ι → ℂ) :=
  row (gas n v g) (fun i => (x i).value n κ) u l

def replacement (n : ℕ) (v κ : ℝ) (x : ι → Letter) :=
  gainOf v κ x • wave n κ (degreeOf x)

def compareAt (v g κ : ℝ) (R : Mat (Pair n)) (x : ι → Letter) (l : List ι) (u : ι → ℂ) :=
  (R * string n v g κ x l u).trace -
  (exp (gas n v g) * (R * replacement n v κ x)).trace

theorem note_target (hl : Whole l) (x : ι → Letter) (y : ι → ℝ) :
    target n v κ (note x y l) = replacement n v κ x := by
  simp only [note,target,replacement,order,amp,List.map_map,Function.comp_def,hl.sum,hl.prod,
    degreeOf,gainOf]

namespace Zone
variable (h : Zone n v g κ)
include h

theorem marked_corner (hl : Whole l) (x : ι → Letter) (i : ι) (R : Mat (Pair n)) :
    AtTimes (compareAt v g κ R x l) (corner i) ((exp (gas n v g)).trace.re *
      (‖R‖ * (4296 * 32^(Fintype.card ι) * jitter n v g κ))) := by
  intro y hy
  obtain ⟨a,d,hw,he⟩ := slice_corner n v g κ x i hl y
  have hs : signed (a++d) = 0 := by
    rw [← hw]
    simpa only [signed,note,List.map_map,Function.comp_def,hl.sum] using hy
  have hh := h.slice_cost R a d hs
  rw [← hw,note_target hl] at hh
  rw [compareAt,string,he,mul_assoc (exp (gas n v g)).trace.re,mul_assoc ‖R‖]
  simpa only [note,List.length_map,hl.size,duration,lengthOne,List.map_map,Function.comp_def,
    hl.sum] using hh

theorem marked (hl : Whole l) (x : ι → Letter) (ht : Times τ) (R : Mat (Pair n)) :
    ‖(R * string n v g κ x l (fun i => (τ i:ℂ))).trace -
      (exp (gas n v g) * (R * replacement n v κ x)).trace‖ ≤
    (exp (gas n v g)).trace.re * (‖R‖ * (4296 * 192^(Fintype.card ι) * jitter n v g κ)) := by
  have hr : Regular (compareAt v g κ R x l) := slice_regular (gas_adj ..) _ _ _ _
  have hp := h.gas_positive
  have he := h.jitter_pos
  apply (simplex hr (by positivity) (fun i => h.marked_corner hl x i R) ht).trans_eq
  rw [show (192:ℝ) = 6*32 by norm_num,mul_pow]
  ring

end Zone

end Coupled

end Exciton
