module

public import Exciton.PearlMean
public import Exciton.PearlReal

/-! Restoring the second particle constraint by a positive average of the same-arc insertions. -/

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

def arcMix (t : Point N → ℝ) (n : ℕ) (F : ℂ → ℂ) :=
  combined (fun j : Fin n => P.sectorArc hN t (mesh n j) (noneAt N))
    (fun j => F (mesh n j))

namespace Settings
variable {P : Tide h hu hw N} (q : P.Settings K ε η γ)
include q
include hN


theorem extract_arcs (hn : Fintype.card (Sites s r N) < n₀)
    (t : Point N → ℝ) (C : Point N → Option Letter) :
    ∑ j : Fin n₀, P.sectorArc hN t (mesh n₀ j) C =
    (n₀:ℂ)*breadth P.W*P.sample (realLift t) C /
      (P.symbol (realLift t) C * P.radius hN (realLift t)) :=
  window_extract h hu hw P.ρ hn q.span P.β P.v P.κ₀ P.m (realLift t) C
    (P.a*P.F:ℝ) (P.symbol (realLift t) C * P.radius hN (realLift t))

theorem exact_mix (hn : Fintype.card (Sites s r N) < n₀)
    (hs : 128*(1+Real.pi*P.W) ≤ γ*Fintype.card (Point N))
    (t : Point N → ℝ) (C : Point N → Option Letter) :
    P.arcMix hN t n₀ (fun ψ => P.indicated hN t ψ C) =
      P.sample (realLift t) C / P.sample (realLift t) (noneAt N) / P.symbol (realLift t) C := by
  have hh (j : Fin n₀) := (q.arc_weight hN (room_mesh j) t hs).ne'
  rw [arcMix,show (fun j : Fin n₀ => P.indicated hN t (mesh n₀ j) C) =
    (fun j => P.sectorArc hN t (mesh n₀ j) C /
      P.sectorArc hN t (mesh n₀ j) (noneAt N)) from rfl,
    combined_ratio hh,q.extract_arcs hN hn,q.extract_arcs hN hn]
  rw [show P.symbol (realLift t) (noneAt N) = 1 from none_label ..,one_mul]
  have hn' : (n₀:ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hn).ne'
  exact combine_norm (mul_ne_zero hn' (Complex.ofReal_ne_zero.mpr
    (breadth_positive q.span).ne')) (q.positive hN (by simp [realLift])).ne'

theorem insertions (hn : Fintype.card (Sites s r N) < n₀)
    (hs : 128*(1+Real.pi*P.W) ≤ γ*Fintype.card (Point N))
    (t : Point N → ℝ) (hd : k₀+1 < Torus.distance i j) (b₁ b₂ : Bool) :
    ‖P.sample (realLift t) (twinLetter i j b₁ b₂) / P.sample (realLift t) (noneAt N) /
      harmonic i j (realLift t) -
      P.arcMix hN t n₀ (fun ψ => P.indicated hN t ψ (solo i b₁ true) *
        P.indicated hN t ψ (solo j b₂ false))‖ ≤
      1280*γ*fade k₀ + 3201*γ/Fintype.card (Point N) := by
  have hi : i ≠ j := by rintro rfl; rw [distance_same] at hd; omega
  rw [← show P.symbol (realLift t) (twinLetter i j b₁ b₂) = harmonic i j (realLift t)
    from twin_symbol hu hw s r hi b₁ b₂ _ _ _,← q.exact_mix hN hn hs t]
  have hg := q.pos
  have hf := fade_nonneg k₀
  exact combined_close (fun l : Fin n₀ => q.arc_weight hN (room_mesh l) t hs)
    (fun l => q.separated hN (room_mesh l) t hd b₁ b₂ hs) (by positivity)

end Settings
end Tide

end Atlas

end Exciton
