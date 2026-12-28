module

public import Exciton.ReservoirHeats
public import Exciton.DeskTilt

/-! Exact one-register Fourier readings and centered transforms. A scalar energy offset cancels from the ratio. -/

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

def reading (f : X → ℝ) (A : Mat X) (z : ℂ) :=
  (exp A * diagonal (fun x => Complex.exp (z * f x))).trace

def Models (f : X → ℝ) (A : Mat X) (D : Data) (t : ℝ) :=
  ∃ q : ℂ, q ≠ 0 ∧ ∀ z, reading f A z = q * D.field t z

theorem reading_zero (f : X → ℝ) (A : Mat X) : reading f A 0 = (exp A).trace := by
  simp [reading]

theorem Models.active (h : Models f A D t) : (exp A).trace ≠ 0 := by
  obtain ⟨q,hq,he⟩ := h
  rw [← reading_zero f,he,D.field_zero]
  exact mul_ne_zero hq (by exact_mod_cast (D.total_pos t).ne')

theorem Models.factor (h : Models f A D t) (z : ℂ) :
    reading f A z = (exp A).trace * Complex.exp (z * D.mean t) * D.centeredExp t z := by
  obtain ⟨q,hq,he⟩ := h
  rw [← reading_zero f,he,he,D.field_zero,Data.centered_factor,neg_mul,Complex.exp_neg]
  have ht : (D.total t:ℂ) ≠ 0 := by exact_mod_cast (D.total_pos t).ne'
  have he := Complex.exp_ne_zero (z*D.mean t)
  field_simp

theorem Models.fourier (h : Models f A D t) (u : ℝ) :
    ‖reading f A (u*Complex.I)‖ = ‖(exp A).trace‖ * ‖D.centeredExp t (u*Complex.I)‖ := by
  rw [h.factor,norm_mul,norm_mul]
  simp [Complex.norm_exp]

theorem piece_register (α β : E → X) (hb : 0 ≤ b) (t : ℝ) :
    Models ordinate (generator α β b + Desk.field ordinate t) (piece α β b) t := by
  have hh : Conserves ordinate (generator α β b) := by
    apply Conserves.smul
    apply Conserves.sum
    intro e p q hp
    rw [ordinate,ordinate,link_comm (α e) (β e) p q hp]
  refine ⟨1,one_ne_zero,fun z => ?_⟩
  rw [reading,one_mul,piece_field α β hb,Matrix.exp_add_of_commute _ _ (field_comm hh _).symm,
    Desk.field,Cold.exp_entries,Matrix.mul_assoc,diagonal_mul_diagonal]
  simp only [add_mul,Complex.exp_add]

end Reservoir

end Exciton
