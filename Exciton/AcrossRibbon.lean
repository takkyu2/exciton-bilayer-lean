module

public import Exciton.LayerShade

/-! Removal of a source on the full row by moving the canonical projection through each gate. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β : ℝ}
variable {π : Z → T} {G : Links T ι} {g : Net Z R} {a : T} {i j : ι}
    {α : R → ι} {r : R} {θ : R → ℝ} {S : Mat (Finset Z)} {W : Mat (Fock Z)}

namespace Layout
variable (D : Layout T Z U)
variable {c : T}
variable {s : Finset T}
variable {M N : Mat (Fock Z)} {H H' : Mat D.Config}
variable {δ ϕ : ι → ℝ}
open Defect
variable {m k : ℕ} {ν η : ℝ}
variable {w x : ℝ} {V : ι → Mat (Fock Z)}
variable {K : ℕ}
variable {L p n : ℕ} {y : ℝ}

open Thermal
variable {u v τ : ℝ}
variable {C : ℝ}

variable {f : ℝ → ℝ → ℝ} {μ : ℝ}

variable {z : T → ℂ} {r₀ : ℝ}

variable {l : ι → ℂ}

open Expansion

open Ribbon Cascade
variable {M₀ : Mat (Fock Z)} {b' : ℝ}
variable {z' : Fin n → T → ℂ} {V' : Fin n → ι → Mat (Fock Z)}
    {q : Fin n → Finset T}

def stripe (z : T → ℂ) (V : ι → Mat (Fock Z)) (τ t : ℝ) :=
  D.gates univ z * exp (D.thermal V τ t)

omit [DecidableEq ι] [DecidableEq T] in
theorem remove_wall (hm : ∀ i, Commute (V i) (numberBlock Z m)) (hf : f m m = 0)
    (τ t : ℝ) (z : T → ℂ) (n : ℕ) :
    Through (sectionAt Z m m) (D.ribbon z V τ t n f) (D.stripe z V τ t) := by
  apply Through.mul
  · rw [section_equal]
    exact (D.gates_comm univ z fun a _ => sector_comm (D.projection_conserves a) m).symm.eq
  have hz := source_level (Z:=Z) m m f
  rw [Through,hf,zero_smul,Matrix.mul_zero] at hz
  apply Through.exp
  rw [Through,Matrix.add_mul,Matrix.smul_mul,hz,smul_zero,add_zero,
    (D.thermal_section hm _ _).eq]

omit [DecidableEq ι] [DecidableEq T] in
theorem row_walls (hm : ∀ j i, Commute (V' j i) (numberBlock Z m)) (hf : f m m = 0)
    (τ t : ℝ) (z' : Fin n → T → ℂ) (L : ℕ) :
    Through (sectionAt Z m m)
      (Cascade.row fun j => D.ribbon (z' j) (V' j) τ t L f)
      (Cascade.row fun j => D.stripe (z' j) (V' j) τ t) := by
  induction n with
  | zero => exact Through.one
  | succ n ih =>
    exact (D.remove_wall (hm 0) hf τ t (z' 0) L).mul
      (ih (V':=Fin.tail V') (fun j => hm j.succ) (Fin.tail z'))

omit [DecidableEq ι] [DecidableEq T] in
theorem wall_bound (hm : ∀ j i, Commute (V' j i) (numberBlock Z m)) (hf : f m m = 0)
    (hn : n = k+k) (hk : 0 < k) (hW : ‖W‖ ≤ 1) {c : Fin n → ℝ}
    (hv : ∀ j, Ribbon.shade k (D.ribbon (z' j) (V' j) τ t n f) ≤ Real.exp (n*c j)*b) :
    ‖(W * sectionAt Z m m * Cascade.row (fun j => D.stripe (z' j) (V' j) τ t)).trace‖ ≤
      Real.exp (∑ j, c j) * b := by
  have ht := D.row_walls hm hf τ t z' n
  rw [Matrix.mul_assoc,← ht,← Matrix.mul_assoc,trace_mul_cycle]
  exact row_bound hn hk hv ((norm_mul_le ..).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (section_cut ..).norm_le).trans hW))

end Layout

end Embed

end Exciton
