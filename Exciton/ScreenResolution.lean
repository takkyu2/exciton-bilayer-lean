module

public import Exciton.ScreenCollect
public import Exciton.ScreenWheel

/-! The exact finite mesh resolution of the identity on the entire two-species space. -/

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
variable {Q Q' : Finset (Point N)} {κ₀ : ℝ} {z : ℂ}
  {θ : Point N → ℂ} {L : ℕ}

variable {A B : Point N → Mat (Fock (Sites s r N))} {Y W : Point N → Mat (TreeState d r)}

theorem collect_sum (Q : Finset (Point N)) (κ : ℝ) (hL : 2 * Fan.count (Arm d) r < L) :
    ∑ u : Point N → Fin L, (reports_lens h hu hw κ (mesh L ∘ u)).collect Q =
      (L:ℂ)^Fintype.card (Point N) • 1 := by
  have he := resample_all
    (X:=fun Q (u : Point N → Fin L) => (reports_lens h hu hw κ (mesh L ∘ u)).collect Q)
    (P:=fun o j => lens h hu hw o κ (mesh L j))
    (fun _ _ ho u => (reports_lens h hu hw κ (mesh L ∘ u)).collect_insert ho)
    (fun u => (reports_lens h hu hw κ (mesh L ∘ u)).collect_empty)
    (fun o => by rw [Fintype.card_fin]; exact lens_sum h hu hw o κ hL)
    (by rw [Fintype.card_fin]; omega) Q
  rw [Fintype.card_fin] at he
  exact he

def fullMeter (κ : ℝ) (θ : Point N → ℂ) :=
  (reports_lens h hu hw κ θ).collect univ

theorem full_meter_real (κ : ℝ) (hr : ∀ o, (θ o).im = 0) :
    (fullMeter h hu hw κ θ).IsHermitian :=
  (reports_lens h hu hw κ θ).collect_real (fun o => lens_real h hu hw o κ (hr o)) univ

theorem full_meter_sum (κ : ℝ) (hL : 2 * Fan.count (Arm d) r < L) :
    ∑ u : Point N → Fin L, fullMeter h hu hw κ (mesh L ∘ u) =
      (L:ℂ)^Fintype.card (Point N) • 1 := collect_sum h hu hw univ κ hL

end Atlas

end Exciton
