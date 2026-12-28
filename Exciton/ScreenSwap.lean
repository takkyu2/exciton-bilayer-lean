module

public import Exciton.ScreenNumber

/-! The linear involution interchanging the electron and hole factors fixes bonds at arbitrary counterflow angles. -/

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
variable {a c : T} {x y : Z}

def interchange (Z : Type) [Fintype Z] [DecidableEq Z] :=
  Desk.pull (Equiv.prodComm (Finset Z) (Finset Z))

theorem interchange_at (N : Mat (Fock Z)) (i j : Fock Z) :
    interchange Z N i j = N i.swap j.swap := rfl

theorem interchange_twice (N : Mat (Fock Z)) : interchange Z (interchange Z N) = N := rfl

theorem interchange_trace (N : Mat (Fock Z)) : (interchange Z N).trace = N.trace :=
  (Equiv.prodComm (Finset Z) (Finset Z)).sum_comp (fun i => N i i)

theorem interchange_real (u : ℝ) (N : Mat (Fock Z)) :
    interchange Z (u • N) = u • interchange Z N := Desk.pull_real ..

theorem interchange_adjoint (N : Mat (Fock Z)) :
    interchange Z Nᴴ = (interchange Z N)ᴴ := rfl

theorem inter_channel (P Q : Mat (Finset Z)) (hp : bar P = P) (hq : bar Q = Q) :
    interchange Z (channel P Q) = channel Q P := by
  change interchange Z (P ⊗ₖ bar Q) = Q ⊗ₖ bar P
  rw [hp,hq]
  ext i j
  rw [interchange_at,kroneckerMap_apply,kroneckerMap_apply]
  exact mul_comm _ _

theorem inter_bond (x y : Z) : interchange Z (bondOp x y) = bondOp x y := by
  rw [bondOp,liftField,map_add,inter_channel _ _ (bar_hop ..) bar_one,
    inter_channel _ _ bar_one (bar_hop ..),add_comm]

theorem inter_site (x : Z) : interchange Z (siteOp x) = siteOp x := by
  rw [siteOp,repulsion,map_sub,interchange_real,inter_channel _ _ (bar_hop ..) (bar_hop ..)]
  rw [show liftField (singleHop x x) = bondOp x x from rfl,inter_bond]

theorem inter_ferry (x : Z) (b : Bool) : interchange Z (ferry x b) = ferry x b := by
  have he : bar (bit x b) = bit x b := by ext; simp [bit,jw,apply_ite (starRingEnd ℂ)]
  exact inter_channel _ _ he he

end Embed.Layout

end Exciton
