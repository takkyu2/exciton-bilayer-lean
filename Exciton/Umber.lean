module

public import Exciton.ScreenReal
public import Exciton.Positivity

/-! Complex conjugation preserves the isolated bands and reverses simultaneous hopping twists. -/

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

omit [Fintype Z] [DecidableEq Z] in
theorem bar_channel (P Q : Mat (Finset Z)) (hp : bar P = P) (hq : bar Q = Q) :
    bar (channel P Q) = channel P Q := by
  change bar (cross P Q) = cross P Q
  rw [bar_cross,hp,hq]

theorem bar_bond (x y : Z) : bar (bondOp x y) = bondOp x y := by
  rw [bondOp,liftField,bar_add,bar_channel _ _ (bar_hop ..) bar_one,
    bar_channel _ _ bar_one (bar_hop ..)]

theorem bar_site (x : Z) : bar (siteOp x) = siteOp x := by
  rw [siteOp,repulsion,bar_sub,bar_smul,bar_channel _ _ (bar_hop ..) (bar_hop ..),
    show liftField (singleHop x x) = bondOp x x from rfl,bar_bond]

theorem bar_ferry (x : Z) (b : Bool) : bar (ferry x b) = ferry x b := by
  have he : bar (bit x b) = bit x b := by ext; simp [bit,jw,apply_ite (starRingEnd ℂ)]
  exact bar_channel _ _ he he

omit [Fintype T] [DecidableEq T] in
theorem bar_energy (a : T) : bar (D.A a) = D.A a := by
  simp only [A,Island.localH,isolated,localEnergy,path,bar_sub,bar_sum,bar_one,bar_add,
    bar_adj,bar_smul,bar_site,bar_csmul,bar_bond,Pi.zero_apply,weight]
  simp

omit [Fintype T] [DecidableEq T] in
theorem bar_projection (a : T) : bar (D.P a) = D.P a := by
  have h := (D.base a).well
  have hu := congrArg bar h.low
  rw [bar_mul,D.bar_energy,show bar (0:Mat (Fock Z)) = 0 by ext; simp] at hu
  have hh := h.kernel hu
  have he := congrArg Matrix.conjTranspose hh
  rw [conjTranspose_mul,← bar_adj,h.cut.1] at he
  have hv := congrArg bar hh
  rw [bar_mul,bar_bar] at hv
  exact he.symm.trans hv

omit [Fintype T] [DecidableEq T] in
theorem bar_population (a : T) (b : Bool) :
    bar (D.sizeAt a b) = D.sizeAt a b := by
  let A := ∑ x, singleHop ((D.piece a).p x) ((D.piece a).p x)
  have ha : bar A = A := by simp only [A,bar_sum,bar_hop]
  rw [sizeAt,population_ship]
  cases b
  · exact bar_channel A 1 ha bar_one
  exact bar_channel 1 A bar_one ha

theorem bar_weight (w t : ℝ) : conj (weight w t) = weight w (-t) := by
  simp [weight,← Complex.exp_conj]

omit [DecidableEq T] in
theorem bar_thermal (α : R → ι) (g : Net Z R) (θ : R → ℝ) (β t : ℝ) :
    bar (D.thermal (bundle α g θ) β t) = D.thermal (bundle α g (-θ)) β t := by
  simp only [thermal,bare,total,bundle,link,singleLink,bar_smul,bar_add,bar_sum,
    D.bar_energy,bar_neg,bar_csmul,bar_adj,bar_bond,Pi.neg_apply,bar_weight]

end Embed.Layout

end Exciton
