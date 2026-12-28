module

public import Exciton.BraceFloor
public import Exciton.BraceRim

/-! The total correction price is exponential only in the enlarged support. -/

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

def bundlePrice (h : Wide s r) {U w : ℝ} (hu : 0 < U) (hw : 0 < w)
    (d : Bool) (L x C : ℝ) :=
  dimCell d s r *
    ((max 1 (coverPrice (h:=h) (hu:=hu) (hw:=hw) (d:=d) x C)) ^ Fintype.card (Plot d s r) *
      (max 1 (innerPrice h hu hw d) * max 1 (startSize d s r) * Real.exp L))

theorem bundle_nn (d : Bool) (L x C : ℝ) :
    0 ≤ bundlePrice h hu hw d L x C := by
  unfold bundlePrice dimCell
  positivity

theorem more {x : ℝ} (hx : 0 ≤ x) {i j : ℕ} (hij : i ≤ j) :
    x^i ≤ max 1 x ^ j :=
  (pow_le_pow_left₀ hx (le_max_right _ _) _).trans
    (pow_le_pow_right₀ (le_max_left _ _) hij)

theorem charge_le (hv : Zone (Fan.count (Arm d) r) D.center g D.width)
    (ht : ‖D.clock‖ ≤ 6) (hp : phaseRoom D.ψ) (hz : D.region)
    (hh : ∀ o : Point N, heatSize h hu hw D.a D.F o ≤ L₀)
    (Q : Finset (Point N)) (x C : ℝ) :
    D.charge x C Q ≤ bundlePrice h hu hw d L₀ x C ^ (touches h hu hw Q).card := by
  let B := touches h hu hw Q
  have hq : Q.card ≤ B.card := card_le_card (in_touches h hu hw Q)
  have hk := rotor_nn (Fan.count (Arm d) r)
  have he := (D.inner_le hv ht hp hz Q).trans (more (by unfold innerPrice; positivity) hq)
  have hr := (D.rim_le hv ht hz (B \ Q)).trans (more (by unfold startSize; positivity)
    (card_le_card (show B \ Q ⊆ B from sdiff_subset)))
  have hu' : 0 ≤ coverPrice (h:=h) (hu:=hu) (hw:=hw) (d:=d) x C := by
    unfold coverPrice patchCost
    positivity
  have hc := more hu' (Nat.mul_le_mul_left (Fintype.card (Plot d s r)) hq)
  rw [pow_mul _ _ B.card] at hc
  rw [charge,bundlePrice,volume_eq,full_size,mul_pow,mul_pow,mul_pow,mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold dimCell; positivity)
  exact mul_le_mul hc (mul_le_mul (mul_le_mul he hr (norm_nonneg _) (by positivity))
    (D.onsite_le hh B) (Real.exp_pos _).le (by positivity)) (by positivity) (by positivity)

end Scene

end Atlas

end Exciton
