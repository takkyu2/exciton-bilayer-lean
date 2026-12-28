module

public import Exciton.StrandBand
public import Exciton.StrandLetters

/-! Single-insertion stability of the actual marked trace after removing the symbol. -/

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

theorem combined_same (he : ∀ o ∈ B, D.C o = C o) (S : Finset (Beats (Event N) n₀)) :
    D.combined n₀ B S = (D.lettersAt C).combined n₀ B S := by
  refine sum_congr rfl fun P hp => ?_
  have hf := (occupied_cover h hu hw).fits.mp (mem_powerset.mp hp)
  rw [D.same_contribution (fun o ho => he o (hf ho)) S]
  refine congrArg (_ * ·) (prod_congr rfl fun o ho => ?_)
  rw [discrepancy,same_defect _ _ _ _ _ _ _ C (he o (mem_sdiff.mp ho).1)]
  rfl

theorem cluster_same (he : ∀ o ∈ B, D.C o = C o) (n : ℕ) :
    D.cluster n B = (D.lettersAt C).cluster n B := by
  have hb : ∏ o ∈ B, D.leading o = ∏ o ∈ B, (D.lettersAt C).leading o := by
    refine prod_congr rfl fun o ho => ?_
    simp only [leading,prior,lead,banks,lettersAt,driverAt,clock,he o ho]
  rw [cluster,cluster,unitize,unitize,hb,correction,correction,Fragments.activity,Fragments.activity]
  refine congrArg (· / freeClocks (factorAt D.fees n) (D.regular n) (nearby (ear n) B) /
    ∏ o ∈ B, (D.lettersAt C).leading o) ?_
  exact sum_congr rfl fun S _ => congrArg ((∏ p ∈ S, pulse (factorAt D.fees n)
    (D.regular n) B p) * ·) (D.combined_same he S)

theorem change_ratio (hN : ∀ i, 3 ≤ N i) {m : ℕ}
    (hc : D.Certified m K ε η) (hc' : (D.lettersAt C).Certified m K ε η)
    (hz : ‖D.z‖ ≤ 2) (i : Point N) (hs : ∀ o, o ≠ i → D.C o = C o) :
    ‖(D.lettersAt C).ratio hN m / D.ratio hN m - 1‖ ≤ 3*(2*η*2^6) := by
  rw [hc.restore hN hz,hc'.restore hN hz,show (D.lettersAt C).signal = D.signal from rfl,
    mul_div_mul_right _ _ (pow_ne_zero _ (show D.signal ≠ 0 from hc.fine.signal_ne hz))]
  apply (hc.stable hN hz).change_one (hc'.stable hN hz) i
  intro n S hi
  exact D.cluster_same (fun o ho => hs o (by rintro rfl; exact hi ho)) n

end Scene

end Atlas

end Exciton
