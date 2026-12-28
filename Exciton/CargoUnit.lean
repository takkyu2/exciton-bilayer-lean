module

public import Exciton.CargoBound
public import Exciton.PassageRim
public import Exciton.ExteriorJoint

/-! The same one-site matrix-unit bound works on either side of the mixed representation. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed.Layout

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β x ε C ρ : ℝ}
    {G : Links T ι} {g : Net Z R} {α : R → ι} {θ : R → ℝ} {δ ϕ : ι → ℝ}
    {V : ι → Mat (Fock Z)} {s r : Finset T} {F I J B : Finset ι}
    {M N : Mat (Fock Z)} {R₀ : ℝ}
variable (D : Layout T Z U)
open Defect Coupled Desk
open scoped Kronecker
variable {Y : Type} [Fintype Y] [DecidableEq Y]
    {e : Y ≃ D.Config} {H K : Mat D.Config} {A B : Mat (Fock Z)}
    {J L : Mat (Fock Z × Y)}
variable {k : ℕ} {a c : T} {z w : ℂ} {ι' : Type} {H' : ι' → Mat (Fock Z)}

theorem next_star (e : Y ≃ D.Config) (a : T) (i j : D.Spin a) :
    (Desk.pull e (D.nextSpin a i j))ᴴ = Desk.pull e (D.nextSpin a j i) := by
  ext u v
  rw [conjTranspose_apply,Desk.pull_apply,Desk.pull_apply,← (D.spin_step a i j).trace,
    ← (D.spin_step a j i).trace,← Matrix.trace_conjTranspose,conjTranspose_mul,
    D.unit_star,spinUnit,D.units_star,Matrix.trace_mul_comm]

theorem next_mul (e : Y ≃ D.Config) (a : T) (i j k : D.Spin a) :
    Desk.pull e (D.nextSpin a i j) * Desk.pull e (D.nextSpin a j k) =
      Desk.pull e (D.nextSpin a i k) := by
  rw [← map_mul]
  have h := (D.spin_step a i j).times (D.spin_step a j k)
  rw [D.unit_times,ite_eq_left rfl] at h
  rw [h.unique (D.spin_step a i k)]

theorem next_norm (e : Y ≃ D.Config) (a : T) (i j : D.Spin a) :
    ‖Desk.pull e (D.nextSpin a i j)‖ ≤ 1 := by
  have hp : Cut (Desk.pull e (D.nextSpin a j j)) :=
    ⟨D.next_star ..,D.next_mul ..⟩
  have he := l2_opNorm_conjTranspose_mul_self (Desk.pull e (D.nextSpin a i j))
  rw [D.next_star,D.next_mul] at he
  nlinarith [hp.norm_le]

theorem mixed_price [Nonempty Y] (e : Y ≃ D.Config) (s : Finset T) (a : T)
    (i j : D.Spin a) (d : ℕ) :
    Dressed D.label d H' 0 (Real.exp (2*d)) (fun _ => D.mixedUnit e s a i j) := by
  unfold mixedUnit
  split
  · exact Dressed.entry (D.unit_price a i j d)
  exact (Dressed.bare _).raise ((D.next_norm e a i j).trans (Real.one_le_exp (by positivity)))

end Embed.Layout

end Exciton
