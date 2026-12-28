module

public import Exciton.FlintCharge
public import Exciton.FlintNote

/-! Simultaneous rotation of exchange coefficients, readout errors and normalization on the unmarked cells. -/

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

def off : Scene h hu hw N := {D with ρ := 0, θ := move a D.θ}

theorem leading (hb : D.C = noneAt N) (o : Point N) :
    (off a D).leading o = D.leading o := by
  simp only [Scene.leading,prior,lead,off,Scene.banks,Scene.driverAt,Scene.clock,hb,noneAt,nameOf]

theorem regular (n : ℕ) (o : Point N) (p : Beats (Event N) n) :
    (off a D).regular n o p = phaseAtCell a p.2 o * D.regular n o p :=
  Tide.name_change _ _ _ _ _

theorem discrepancy (hN : ∀ i, 3 ≤ N i) (hl : Whole D.order) (hb : D.C = noneAt N)
    (S : Finset (Beats (Event N) n)) (o : Point N) :
    (off a D).discrepancy n S o = checkAt a S o * D.discrepancy n S o := by
  rw [Scene.difference,Scene.difference,leading a D hb]
  have he : (off a D).exterior S o = checkAt a S o * D.exterior S o := by
    simp only [Scene.exterior,off,Scene.driverAt,Scene.banks,Scene.width,Scene.clock,hb,
      observe_step a h hu hw hN hl,mul_assoc]
  simp only [he,regular,prod_mul_distrib,checkAt]
  ring

theorem clocks (hN : ∀ i, 3 ≤ N i) (hg : chart (side s r) D.ρ a B)
    {p : Beats (Event N) n} (hp : p ∈ nearby (ear n) B) :
    factorAt D.fees n p = factorAt (off a D).fees n p * ∏ o, phaseAtCell a p.2 o := by
  obtain ⟨o,ho,hp⟩ := mem_biUnion.mp hp
  have hs : origin p.2 ∈ B ∨ arrival p.2 ∈ B := by
    rcases (hears_iff ..).mp hp with rfl|rfl
    · exact .inl ho
    exact .inr ho
  have ht : -((side s r p.2.2.1.val.1:ℝ) * D.ρ p.2.2.1.val.1) =
      a (origin p.2) - a (arrival p.2) := by
    rw [← hg _ _ hs,neg_sub]; rfl
  rw [factorAt,factorAt,mul_assoc,endpoints hN]
  unfold Scene.fees fee Atlas.multiplier phaseStep
  rw [ht,tone_identity _ _ _ p.2.2.1.val.2.1 p.2.2.1.val.2.2]
  simp only [off,Scene.width,Pi.zero_apply,mul_zero,neg_zero]

end Rime

end Atlas
end Exciton
