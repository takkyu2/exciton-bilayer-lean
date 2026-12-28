module

public import Exciton.FlintPortion

/-! Exact gauge identity for the normalized activity of an arbitrary supported set, before any limiting process. -/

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

variable {B Q : Finset (Point N)} {ρ : Axis d → ℝ} {e : Event N} {P : Axis d → ℕ}

variable {a} {j₀ : BayPair h hu hw N} {I : Finset (BayPair h hu hw N)}
    {R : Finset (Place s r N)} {D : Scene h hu hw N}

open Census Fragments
variable (a) (D)

open Knots
open scoped Classical

theorem combined (hN : ∀ i, 3 ≤ N i) (hd : SignsAt h hu hw N D.δ) (hl : Whole D.order)
    (hb : D.C = noneAt N) (hg : chart (side s r) D.ρ a B) (S : Finset (Beats (Event N) n)) :
    (off a D).combined n B S = (∏ o ∈ B, checkAt a S o) * D.combined n B S := by
  rw [Scene.combined,Scene.combined,groupSum,groupSum,mul_sum]
  refine sum_congr rfl fun P hp => ?_
  have hf := (occupied_cover h hu hw).fits.mp (mem_powerset.mp hp)
  have he : (off a D).contribution P S =
      (∏ o ∈ occupied h hu hw P, checkAt a S o) * D.contribution P S := by
    rw [Scene.contribution,Scene.contribution]
    split
    · exact portion a D hN hd hl hb (hg.restrict hf) S
    rw [mul_zero]
  rw [he,← prod_sdiff hf]
  simp only [discrepancy a D hN hl hb,prod_mul_distrib]
  ring

theorem pulse_step (hN : ∀ i, 3 ≤ N i) (hg : chart (side s r) D.ρ a B)
    {p : Beats (Event N) n} (hp : p ∈ nearby (ear n) B) (Q : Finset (Point N)) :
    pulse (factorAt D.fees n) (D.regular n) Q p =
      pulse (factorAt (off a D).fees n) ((off a D).regular n) Q p *
        ∏ o ∈ Q, phaseAtCell a p.2 o := by
  rw [pulse,pulse,clocks a D hN hg hp,← prod_mul_prod_compl Q (phaseAtCell a p.2)]
  simp only [regular,prod_mul_distrib]
  ring

theorem cluster (hN : ∀ i, 3 ≤ N i) (hd : SignsAt h hu hw N D.δ) (hl : Whole D.order)
    (hb : D.C = noneAt N) (hg : chart (side s r) D.ρ a B) (n : ℕ) :
    D.cluster n B = (off a D).cluster n B := by
  have he : ∏ o ∈ B, D.leading o = ∏ o ∈ B, (off a D).leading o :=
    prod_congr rfl fun o _ => (leading a D hb o).symm
  rw [Scene.cluster,Scene.cluster,unitize,unitize,he,Scene.correction,Scene.correction,
    Fragments.activity,Fragments.activity]
  refine congrArg (· / ∏ o ∈ B, (off a D).leading o) (congrArg₂ (· / ·) ?_ ?_)
  · refine sum_congr rfl fun S hs => ?_
    rw [item,item,combined a D hN hd hl hb hg S,
      prod_congr rfl (fun p hp => pulse_step a D hN hg (mem_powerset.mp hs hp) B),prod_mul_distrib,
      prod_comm (s:=S) (t:=B)]
    rw [mul_assoc]
    rfl
  refine prod_congr rfl fun p hp => congrArg (1 + ·) ?_
  simpa only [prod_empty,mul_one] using pulse_step a D hN hg hp ∅

end Rime

end Atlas
end Exciton
