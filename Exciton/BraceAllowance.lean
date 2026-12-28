module

public import Exciton.BraceRebate
public import Exciton.BraceCharge
public import Exciton.StrandStable

/-! An explicit positive threshold per microscopic contact or excited island. -/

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

variable {g v₃ C₀ X₀ : ℝ}

variable {L₀ a₁ K ε η y₀ : ℝ}

def markAllowance (h : Wide s r) {U w : ℝ} (hu : 0 < U) (hw : 0 < w)
    (d : Bool) (L a x C η : ℝ) :=
  Fragments.threshold (markCount d s r) (2*touchFactor d s r)
    (bundlePrice h hu hw d L x C) (floorSize d s r L a η)

theorem allowance_pos (d : Bool) (L a x C η : ℝ) :
    0 < markAllowance h hu hw d L a x C η := Fragments.threshold_pos ..

theorem buy (hL : 1 ≤ L₀) (hη : 0 < η) (ha : D.a ≤ a₁)
    (hc : ∀ o, L₀⁻¹ ≤ ‖cellTrace D.driverAt o‖) (hz : D.region) (hb : clear D.C)
    (hs : ‖D.shift‖ ≤ 6) (hm : |D.meanCell| ≤ Fintype.card (Cell d s r))
    (hv : Zone (Fan.count (Arm d) r) D.center g D.width)
    (ht : ‖D.clock‖ ≤ 6) (hp : phaseRoom D.ψ)
    (hh : ∀ o : Point N, heatSize h hu hw D.a D.F o ≤ L₀) (x C : ℝ) :
    D.affordable x C (markAllowance h hu hw d L₀ a₁ x C η) η := by
  intro I R Q
  have hf := floor_pos d s r hL hη a₁
  have he := allowance_pos (h:=h) (hu:=hu) (hw:=hw) d L₀ a₁ x C η
  have hn : (touches h hu hw Q).card ≤ (2*touchFactor d s r)*(I.card+R.card) := by
    simpa [occupied,Q] using occupied_size h hu hw (I.disjSum R)
  refine (mul_le_mul_of_nonneg_left (D.charge_le hv ht hp hz hh Q x C)
    (pow_nonneg he.le _)).trans ?_
  refine (Fragments.purchase (bundle_nn (h:=h) (hu:=hu) (hw:=hw) d L₀ x C) hf he.le le_rfl hn).trans ?_
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Fragments.rebate_pos _).le _)
  rw [← prod_const]
  exact prod_le_prod₀ (fun _ _ => hf.le) fun o _ => D.floor_le hL hη ha hc hz hb hs hm o

end Scene

end Atlas

end Exciton
