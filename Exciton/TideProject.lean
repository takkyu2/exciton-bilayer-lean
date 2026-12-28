module

public import Exciton.TideCertify
public import Exciton.TidePhase

/-! Positivity and the pair-symbol estimate at both fixed microscopic particle numbers. -/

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

def Test (θ : Point N → ℂ) (error : ℝ) :=
  0 < P.sample θ (noneAt N) ∧
  ∀ C : Point N → Option Letter, clear C → ∀ o u : Point N,
    (∀ i, i ≠ o → i ≠ u → C i = none) →
    ‖P.sample θ C / P.sample θ (noneAt N) / P.symbol θ C - 1‖ ≤ error

namespace Settings
variable {P : Tide h hu hw N} (q : P.Settings K ε η γ)
include q

include hN

theorem line_band (hz : ∀ o, |(θ₀ o).im| ≤ 1) (hp : phaseRoom ψ) :
    Glide.band (P.line hN θ₀ (noneAt N) ψ) (Fintype.card (Point N)) γ := by
  intro z hx
  rw [q.line_eq hN hz,norm_div,norm_mul,q.unit hN hz,mul_one,← norm_div]
  exact q.band hN hz none_clear hp z hx

theorem line_away (hz : ∀ o, |(θ₀ o).im| ≤ 1) (hc : clear C) (hp : phaseRoom ψ) :
    distant (P.line hN θ₀ C ψ) (Fintype.card (Point N)) P.W := by
  intro z hx hy ht
  rw [q.line_eq hN hz,norm_mul,q.unit hN hz,mul_one]
  exact q.away hN hz hc hp z hx hy ht

theorem line_close (hz : ∀ o, |(θ₀ o).im| ≤ 1) (hc : clear C) (hp : phaseRoom ψ)
    (o p : Point N) (hq : ∀ i, i ≠ o → i ≠ p → C i = none) :
    Close (P.line hN θ₀ (noneAt N) ψ) (P.line hN θ₀ C ψ)
      (Fintype.card (Point N)) γ P.W := by
  refine ⟨?_,q.line_away hN hz hc hp⟩
  intro z hx
  have hu := norm_ne_zero_iff.mp (ne_of_eq_of_ne (q.unit hN hz) one_ne_zero)
  rw [q.line_eq hN hz,q.line_eq hN hz,mul_div_mul_right _ _ hu]
  exact (q.close hN hz hc hp o p hq).center z hx

theorem canonical (hs : 128*(1+Real.pi*P.W) ≤ γ*Fintype.card (Point N))
    (hr : ∀ o, (θ₀ o).im = 0) :
    P.Test θ₀ (8212*γ) := by
  have hz : ∀ o, |(θ₀ o).im| ≤ 1 := by simp [hr]
  obtain ⟨hp,hh⟩ := projection h hu hw P.ρ (β:=P.β) (τ₀:=P.v) (κ:=P.κ₀)
    (m₀:=P.m) (c:=P.a*P.F) q.span q.pos q.upper hs (P.radius hN)
    (fun θ ht ψ he => by
      rw [← P.none_line]
      exact q.line_band hN (by simp [ht]) he)
    hr (q.positive hN hz) (fun ψ he => by
      rw [← P.none_line]
      exact q.line_away hN hz none_clear he)
  refine ⟨hp,fun C hc o u hq => hh C (P.symbol θ₀ C) ?_⟩
  intro ψ he
  rw [← P.none_line]
  exact q.line_close hN hz hc he o u hq

end Settings

end Tide

end Atlas

end Exciton
