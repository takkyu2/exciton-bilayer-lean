module

public import Exciton.ScreenSwap

/-! Layer interchange preserves the entire heat matrix and the local low bands. -/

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

omit [Fintype T] [DecidableEq T] in
theorem inter_energy (a : T) : interchange Z (D.A a) = D.A a := by
  simp only [A,Island.localH,isolated,localEnergy,path,map_sub,map_sum,map_one,map_add,
    interchange_adjoint,interchange_real,inter_site,map_smul,inter_bond]

omit [Fintype T] [DecidableEq T] in
theorem inter_projection (a : T) : interchange Z (D.P a) = D.P a := by
  have h := (D.base a).well
  have hu := congrArg (interchange Z) h.low
  rw [map_mul,D.inter_energy,map_zero] at hu
  have hh := h.kernel hu
  have he := congrArg Matrix.conjTranspose hh
  rw [conjTranspose_mul,← interchange_adjoint,h.cut.1] at he
  have hv := congrArg (interchange Z) hh
  rw [map_mul,interchange_twice] at hv
  exact he.symm.trans hv

omit [Fintype T] [DecidableEq T] in
theorem inter_population (a : T) (b : Bool) :
    interchange Z (D.sizeAt a b) = D.sizeAt a (!b) := by
  let A := ∑ x, singleHop ((D.piece a).p x) ((D.piece a).p x)
  have ha : bar A = A := by
    ext i j
    simp only [A,bar_apply,Matrix.sum_apply,map_sum]
    exact sum_congr rfl fun x _ => congrFun (congrFun (bar_hop _ _) i) j
  rw [sizeAt,sizeAt,population_ship,population_ship]
  cases b
  · exact inter_channel A 1 ha bar_one
  exact inter_channel 1 A bar_one ha

omit [DecidableEq T] in
theorem inter_thermal (α : R → ι) (g : Net Z R) (θ : R → ℝ) (β t : ℝ) :
    interchange Z (D.thermal (bundle α g θ) β t) = D.thermal (bundle α g θ) β t := by
  simp only [thermal,bare,total,bundle,link,singleLink,interchange_real,map_add,map_sum,
    D.inter_energy,map_neg,map_smul,interchange_adjoint,inter_bond]

end Embed.Layout

end Exciton
