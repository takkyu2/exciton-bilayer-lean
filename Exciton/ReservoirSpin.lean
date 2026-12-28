module

public import Exciton.ReservoirRead
public import Exciton.CoupledScalar

/-! The measured spin pair has the angular-momentum tower as its exact charge distribution. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Reservoir

open Filter Topology
open Coupled Desk Magnet
open scoped ComplexOrder ComplexConjugate
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E]
  {A : Mat X} {i j : X} {a t g v b u ε c : ℝ} {n : ℕ} {z : ℂ} {D : Data} {f : X → ℝ}

def combine (p : Pair n) := Coupled.coord p.1 + Coupled.coord p.2

theorem field_mag (n : ℕ) (z : ℂ) :
    diagonal (fun p : Pair n => z * (combine p:ℂ)) = z • mag n := by
  ext p q
  rw [Matrix.smul_apply,diagonal_apply,mag_entry]
  split
  · unfold combine Coupled.coord
    push_cast
    ring
  simp

theorem tower_tag (n : ℕ) (g t : ℝ) (z : ℂ) :
    reading combine (tilted n (-g:ℝ) t) z = (tower n g).field t z := by
  have hh : Commute (tilted n (-g:ℝ) t) (z • mag n) :=
    (((mag_comm n).smul_left _).add_left ((Commute.refl (mag n)).smul_left _)).smul_right _
  rw [reading,← Cold.exp_entries,field_mag,← Matrix.exp_add_of_commute _ _ hh,
    tower_field,tilted,tilted,add_smul,add_assoc]

theorem tower_register (n : ℕ) (d : ℂ) (v g : ℝ) :
    Models combine (d • 1 + gas n v g) (tower n g) (2*g*v) := by
  have he : d • 1 + gas n v g =
      (d - (g:ℂ)*((v^2-(n+1:ℝ):ℝ):ℂ)) • 1 + tilted n (-g:ℝ) ((2*g*v:ℝ):ℂ) := by
    rw [gas,Coupled.cost,tilted]
    simp only [← Complex.coe_smul,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_ofNat]
    module
  rw [he]
  refine ⟨Complex.exp (d - (g:ℂ)*((v^2-(n+1:ℝ):ℝ):ℂ)),Complex.exp_ne_zero _,fun z => ?_⟩
  rw [← tower_tag,reading,heat_shift,Matrix.smul_mul,trace_smul,smul_eq_mul]
  rfl

end Reservoir

end Exciton
