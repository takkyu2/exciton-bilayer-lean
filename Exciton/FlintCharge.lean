module

public import Exciton.FlintEvent
public import Exciton.FlintHeat

/-! Accumulate exactly the phases of the selected clocks and the ordinary register readings. -/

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

def checkAt (a : Point N → ℝ) (S : Finset (Beats (Event N) n)) (o : Point N) :=
  ∏ p ∈ S, phaseAtCell a p.2 o

omit [∀ i, NeZero (N i)] in
theorem check_ne (S : Finset (Beats (Event N) n)) (o : Point N) : checkAt a S o ≠ 0 :=
  prod_ne_zero_iff.mpr (fun _ _ => Tide.gain_ne _ _)

theorem register_share (s r : ℕ) [NeZero s] [NeZero r] (O : Finset (Point N)) (e : Event N) :
    ∏ i ∈ registers s r O, share a e i = ∏ o ∈ O, phaseAtCell a e o := by
  rw [registers,prod_filter,Fintype.prod_sum_type]
  simp only [registerHome,share,ite_self,prod_const_one,mul_one]
  rw [← prod_filter,filter_mem_eq_inter,univ_inter]

variable (h : Wide s r) (hu : 0 < U) (hw : 0 < w)

theorem clock (hN : ∀ i, 3 ≤ N i) (κ : ℝ) (O : Finset (Point N))
    (S : Finset (Beats (Event N) n)) (p : Beats (Event N) n) :
    let A := Partitioned.slice (registers s r O) (Partitioned.selected (shoot s r κ) S p)
    Clockwork.pick S (fun q => ∏ o ∈ O, phaseAtCell a q.2 o) p • rotate (desk a h hu hw) A = A := by
  dsimp only
  rw [selected_eq,Clockwork.pick]
  by_cases hp : p ∈ S
  · rw [ite_eq_left hp,ite_eq_left hp,← register_share a s r O p.2]
    exact (compatible a h hu hw).scale (active a hN κ p.2) _
  rw [ite_eq_right hp,ite_eq_right hp,one_smul,slice_one,Flint.one]

theorem observe_step (hN : ∀ i, 3 ≤ N i) (hl : Whole l) (t F κ : ℝ) (x : ℂ)
    (θ : BlockId s r N → ℂ) (S : Finset (Beats (Event N) n)) (o : Point N) :
    measured (drivenHeat h hu hw t F) κ (noneAt N) x (move a θ) l S o =
      checkAt a S o * measured (drivenHeat h hu hw t F) κ (noneAt N) x θ l S o := by
  let i := spineId s r o
  let J := initialRead κ (noneAt N) x θ i
  let Y p := Clockwork.pick S (fun q => shoot s r κ q.2 i) p
  have hy (p) : Clockwork.pick S (fun q => phaseAtCell a q.2 o) p • rotate (charges a i) (Y p) = Y p := by
    by_cases hp : p ∈ S
    · dsimp only [Y]
      rw [Clockwork.pick,Clockwork.pick,ite_eq_left hp,ite_eq_left hp]
      exact active a hN κ p.2 i
    simp [Clockwork.pick,hp,Y]
  have hh := ordered_trace (rounds_full hl n) (heat a h hu hw t F i) hy
    (fun _ => Clockwork.stride (Event N) n) J
  dsimp only [J] at hh
  rw [initial] at hh
  exact hh

end Rime

end Atlas
end Exciton
