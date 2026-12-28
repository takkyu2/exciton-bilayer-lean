module

public import Exciton.FlintTensor
public import Exciton.HelixWord

/-! Identify the cellwise phases of all registers including dimer and number reservoirs. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

open Grove Grove.Fan Torus Magnet Cold Embed Spread Fermi Virtual Coupled Desk
open Layout Thermal Ribbon Expansion Partitioned Clockwork Filter Topology
open scoped Kronecker ComplexConjugate ComplexOrder
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {N : Axis d → ℕ} [∀ i, NeZero (N i)]
    {U w : ℝ} {h : Wide s r} {hu : 0 < U} {hw : 0 < w}

open Reservoir
namespace Rime

open Flint Helix
variable (a : Point N → ℝ) {o : Point N} {i : BlockId s r N} {j : Rack d s r}
    {κ t F : ℝ} {x y z : ℂ} {O : Finset (Point N)} {θ : BlockId s r N → ℂ}
    {l : List (Event N)} {n : ℕ} {S : Finset (Beats (Event N) n)}

def lifts (a : Point N → ℝ) (p : Place s r N) := a p.2

def charges (a : Point N → ℝ) (i : BlockId s r N) (x : Register i) :=
  2*a (registerHome i)*loadAt i x

def move (a : Point N → ℝ) (θ : BlockId s r N → ℂ) (i : BlockId s r N) :=
  θ i + ((2*a (registerHome i):ℝ):ℂ)

def desk (h : Wide s r) (hu : 0 < U) (hw : 0 < w) :=
  Flint.spin (building h hu hw N) (lifts a) ∘ basis h hu hw N

variable (h : Wide s r) (hu : 0 < U) (hw : 0 < w)

theorem table_weight (σ τ : Board s r N) : desk a h hu hw τ - desk a h hu hw σ =
    ∑ o, 2*a o * ((∑ m, quantum h hu hw τ (m,o)) - ∑ m, quantum h hu hw σ (m,o)) := by
  unfold desk Function.comp Flint.spin
  rw [← sum_sub_distrib,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun o _ => ?_
  rw [← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  simp only [basis,quantum,lifts,Equiv.coe_fn_mk]
  ring

theorem compatible : Compatible (desk a h hu hw) (charges a) := by
  intro σ τ
  rw [table_weight]
  simp only [cell_load]
  simp only [charges,Fintype.sum_sum_type,Fintype.sum_prod_type,registerHome,
    add_sub_add_comm,mul_add,mul_sub,mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib]

omit [∀ (i : Axis d), NeZero (N i)] in
theorem spine (o : Point N) (M : Mat (TreeState d r)) :
    rotate (charges (s:=s) a (spineId s r o)) M = roll Coupled.level ((2*a o:ℝ):ℂ) M := by
  ext v w
  rw [entry,roll_apply]
  simp only [charges,registerHome,loadAt,Coupled.coord,Coupled.level,
    Virtual.phase,Coupled.phase]
  push_cast
  congr 3
  ring

end Rime

end Atlas
end Exciton
