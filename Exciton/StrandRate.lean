module

public import Exciton.StrandScale

/-! Pointwise domination of exterior cells in the presence of physical marks. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

open Grove Grove.Fan
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b u : Bool}

variable {a a' : Arm d} {k k' : Fin (len s r)} {j₀ j₁ : Fin (2*r)}
  {p q : Spot} {t v : ℤ} {x y : Wood d s r}

open Torus
variable {i₀ i₁ : Axis d}

variable {c c' : Full d s r} {a₀ a₁ : Cell d s r}

open Magnet Cold Embed Spread
variable {U w : ℝ} {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
  {e f : Duo d s r} {l : Lone d s r}

variable {m n : Twig d s r} {j₁' : Plot d s r}

variable {i₂ : Axis d}

open Fermi Virtual

variable {N : Axis d → ℕ} [∀ i, NeZero (N i)] {o o' o₀ o₁ : Point N}
    {l' : Lone d s r}

variable {v₀ v₁ : Channel s r N} {z₀ z₁ : SmallEdge d s r}
    {a₂ a₃ : Place s r N}

open Coupled
variable {i₃ i₄ : Rack d s r} {σ τ : Board s r N}

variable (h : Wide s r) (hu : 0 < U) (hw : 0 < w)

open Desk
variable (hN : ∀ i, 3 ≤ N i) (ρ : Axis d → ℝ)

variable {a₄ F : ℝ} {ζ : ℂ}

open scoped Kronecker ComplexConjugate ComplexOrder
variable {κ : ℝ}

open Layout Thermal Ribbon Expansion
variable {δ : BayPair h hu hw N → ℝ} {z z' : ℂ} {β τ₀ a : ℝ}
  {S R : Finset (Place s r N)} {I : Finset (BayPair h hu hw N)}
  {M : Mat (Fock (Sites s r N))} {J : Mat (Fock (Sites s r N) × Board s r N)}

open Partitioned Clockwork Filter Topology
variable {Q Q' B B' : Finset (Point N)} {n₀ : ℕ} {l₀ : List (Event N)}
    {θ : Point N → ℂ} {C : Point N → Option Letter}
namespace Scene
variable {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
variable (D : Scene h hu hw N)

open Census Fragments
variable {P P' : Finset (BayPair h hu hw N ⊕ Place s r N)}
open scoped Classical

open Reservoir Knots
variable {K ε η ε' : ℝ}

def jumps (n : ℕ) (o : Point N) (p : Beats (Event N) n) := jumpScale o p.2

def rate (n : ℕ) (_ : Beats (Event N) n) := durationFee (1024*D.a/s) n

theorem standard_major (hN : ∀ i, 3 ≤ N i) (hc : Fine d s r hu hw D.a D.F K ε η)
    (hx : |D.z.re| ≤ 2) (hz : D.region) (hb : clear D.C) (hl : Whole D.order)
    (hn : 0 < n₀) :
    Major (factorAt D.fees n₀) (D.regular n₀) (D.discrepancy n₀)
      (D.initialSize η) (jumps n₀) (D.rate n₀) := by
  have hf := hc.base.field
  have ht := read_major hN D.driverAt D.width D.C D.θ D.order D.clock
    (fee_bound h hu hw D.ρ hc.base.rates hc.base.time.le) hn hl hz hc.base.error.err
    hf.1 hc.base.offset (by
      intro o
      unfold driverAt drivenHeat
      rw [tree_driver]
      exact hf.2)
  refine ⟨ht.letter,?_,ht.edge⟩
  intro S o
  rw [discrepancy,norm_mul]
  refine (mul_le_mul_of_nonneg_right (ht.defect S o) (norm_nonneg _)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (D.defect_cost hc hx hz hb o) (by positivity)

theorem late_pulse (hN : ∀ i, 3 ≤ N i) (hc : Fine d s r hu hw D.a D.F K ε η)
    (hx : |D.z.re| ≤ 2) (hz : D.region) (hb : clear D.C) (hl : Whole D.order) :
    ∀ᶠ n in atTop, ∀ p, 1 + pulse (factorAt D.fees n) (D.regular n) ∅ p ≠ 0 := by
  filter_upwards [late_fee (1024*D.a/s)] with n hn
  exact (D.standard_major hN hc hx hz hb hl hn.1).not_zero (fun _ => hn.2)

end Scene

end Atlas

end Exciton
