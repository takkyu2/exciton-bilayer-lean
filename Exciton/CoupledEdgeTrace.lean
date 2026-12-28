module

public import Exciton.CoupledRoll

/-! The real-time estimate applies at every vertex of the simplex. -/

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

def lineTrace (n : ℕ) (v g κ : ℝ) (x : ι → Letter) (l : List ι) (u : ι → ℂ) :=
  (row (gas n v g) (fun i => (x i).value n κ) u l).trace -
  (∏ i, (x i).signal v κ) • (exp (gas n v g)).trace

theorem Whole.sum {R : Type} [AddCommMonoid R] (h : Whole l) (f : ι → R) :
    (l.map f).sum = ∑ i, f i := by rw [← List.sum_toFinset f h.once,h.full]

theorem Whole.prod {R : Type} [CommMonoid R] (h : Whole l) (f : ι → R) :
    (l.map f).prod = ∏ i, f i := by rw [← List.prod_toFinset f h.once,h.full]

namespace Zone
variable (h : Zone n v g κ)
include h

theorem edge_trace (hl : Whole l) (hx : ∑ i, (x i).charge = 0) (i : ι) :
    AtTimes (lineTrace n v g κ x l) (corner i)
      ((exp (gas n v g)).trace.re * (200 * 32^(Fintype.card ι) * jitter n v g κ)) := by
  intro y hy
  obtain ⟨d,hd,he⟩ := row_corner (gas n v g) (fun i => (x i).value n κ) i hl y
  let w : List Moment := d.map fun j => (x j,y j)
  have hs : signed w = 0 := by
    simpa only [signed,w,List.map_map,Function.comp_def,hd.sum] using hy
  have hq : order w = 0 := by
    simpa only [order,w,List.map_map,Function.comp_def,hd.sum] using hx
  have hw : raw n v g κ w = row (gas n v g) (fun i => (x i).value n κ) (assemble 0 y) d := by
    simp [raw,row,w,Function.comp_def,assemble]
  have hh := h.closed w hs hq
  rw [lineTrace,he,mul_assoc]
  simpa only [hw,amp,duration,w,List.map_map,List.length_map,Function.comp_def,hd.sum,
    hd.prod,hd.size,lengthOne] using hh

theorem ordered (hl : Whole l) (hx : ∑ i, (x i).charge = 0) (ht : Times τ) :
    ‖lineTrace n v g κ x l (fun i => (τ i:ℂ))‖ ≤
      (exp (gas n v g)).trace.re * (200 * 192^(Fintype.card ι) * jitter n v g κ) := by
  have hr : Regular (lineTrace n v g κ x l) := row_regular (gas_adj ..) _ _ _
  have hp := h.gas_positive
  have he := h.jitter_pos
  apply (simplex hr (by positivity) (h.edge_trace hl hx) ht).trans_eq
  rw [show (192:ℝ) = 6*32 by norm_num,mul_pow]
  ring

end Zone

end Coupled

end Exciton
