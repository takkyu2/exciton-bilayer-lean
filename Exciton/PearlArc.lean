module

public import Exciton.PearlLine
public import Exciton.NacreArc

/-! The fixed-difference phase arc: exact ratios and a truncated two-insertion bound. -/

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
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b : Bool}

variable {a a' : Arm d} {k k' : Fin (len s r)} {j₀ j₁ : Fin (2*r)}
  {t v : ℤ} {x y : Wood d s r}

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

namespace Tide
open Glide Reservoir
variable {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
variable (P : Tide h hu hw N)
variable {K ε η γ : ℝ} {θ₀ : Point N → ℂ} {ψ z₀ : ℂ}

variable {φ : Point N → ℂ}

open Knots
variable {i : Point N} {k₀ : ℕ}

variable {j : Point N} {x y x' y' : ℂ}

variable {b₁ b₂ b₃ : Bool}

variable {t₀ : Point N → ℝ}

def sectorArc (t : Point N → ℝ) (ψ : ℂ) (C : Point N → Option Letter) :=
  Glide.arc (P.line hN (realLift t) C ψ) (Real.pi*P.W) 0

def indicated (t : Point N → ℝ) (ψ : ℂ) (C : Point N → Option Letter) :=
  P.sectorArc hN t ψ C / P.sectorArc hN t ψ (noneAt N)

namespace Settings
variable {P : Tide h hu hw N} (q : P.Settings K ε η γ)
include q
include hN


theorem solitary (hp : phaseRoom ψ) (t : Point N → ℝ) (i : Point N) (b₁ b₂ : Bool)
    (hs : 128*(1+Real.pi*P.W) ≤ γ*Fintype.card (Point N)) :
    ‖P.indicated hN t ψ (solo i b₁ b₂) -
      P.message hN (realLift t) ψ (q.profile_real hN t hp).center (solo i b₁ b₂)‖ ≤
      640*γ/Real.sqrt (Fintype.card (Point N)) := by
  have ht : coverBand (realLift t) := by simp [coverBand,realLift]
  rw [← q.message_eq hN ht]
  exact (q.profile_real hN t hp).estimate_arc
    (q.line_close hN ht (solo_clear i b₁ b₂) hp i i (solo_off i b₁ b₂))
    (P.line_smooth hN _ _ ψ) hs

theorem separated (hp : phaseRoom ψ) (t : Point N → ℝ) (hd : k₀+1 < Torus.distance i j)
    (b₁ b₂ : Bool) (hs : 128*(1+Real.pi*P.W) ≤ γ*Fintype.card (Point N)) :
    ‖P.indicated hN t ψ (twinLetter i j b₁ b₂) -
      P.indicated hN t ψ (solo i b₁ true) * P.indicated hN t ψ (solo j b₂ false)‖ ≤
      1280*γ*fade k₀ + 3201*γ/Fintype.card (Point N) := by
  have ht : coverBand (realLift t) := by simp [coverBand,realLift]
  have ha := q.line_close hN ht (solo_clear i b₁ true) hp i i (solo_off i b₁ true)
  have hb := q.line_close hN ht (solo_clear j b₂ false) hp j j (solo_off j b₂ false)
  have hc := q.line_close hN ht (twin_clear i j b₁ b₂) hp i j (twin_support i j b₁ b₂)
  have hn := mul_nonneg (by linarith [q.pos] : 0 ≤ 80*γ) (fade_nonneg k₀)
  refine ((q.profile_real hN t hp).covariance ha hb (P.line_smooth hN _ _ ψ)
    (P.line_smooth hN _ _ ψ) hn ?_ hc (P.line_smooth hN _ _ ψ) hs).trans_eq (by ring)
  intro z hz
  simp only [q.message_eq hN ht]
  exact q.factor_error hN ht hp hz hd b₁ b₂

end Settings
end Tide

end Atlas

end Exciton
