module

public import Exciton.LocatorPhase
public import Exciton.LocatorTurn

/-! A common reference phase controls a complex one-coordinate perturbation after both projections. -/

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

namespace Settings
variable {P : Tide h hu hw N} (q : P.Settings K ε η γ)
include q
include hN

theorem wide_band (hz : ∀ o, |(θ₀ o).im| ≤ 1) (hp : phaseRoom ψ) :
    Glide.band (P.line hN θ₀ (noneAt N) ψ) (Fintype.card (Point N)) (4*γ) := by
  intro z hx
  have hg : γ * Fintype.card (Point N) ≤ 4*γ * Fintype.card (Point N) :=
    mul_le_mul_of_nonneg_right (by linarith [q.pos]) (by positivity)
  obtain ⟨ha,hb⟩ := q.line_band hN hz hp z hx
  exact ⟨(Real.exp_le_exp.mpr (neg_le_neg hg)).trans ha,hb.trans (Real.exp_le_exp.mpr hg)⟩

theorem turned_close (hz : ∀ o, |(θ₀ o).im| ≤ 1) (ht : ∀ o, |(φ o).im| ≤ 1)
    (hc : clear C) (hp : phaseRoom ψ) (i j k : Point N)
    (hs : ∀ o, o ≠ i → θ₀ o = φ o) (hq : ∀ o, o ≠ j → o ≠ k → C o = none) :
    Close (P.line hN θ₀ (noneAt N) ψ) (P.rotated hN θ₀ φ C ψ)
      (Fintype.card (Point N)) (4*γ) P.W := by
  constructor
  · intro z hx
    have hu := norm_ne_zero_iff.mp (ne_of_eq_of_ne (q.unit hN hz) one_ne_zero)
    rw [q.line_eq hN hz,q.rotated_eq hN hz,mul_div_mul_right _ _ hu]
    have h₀ := q.disk hz none_clear hp hx
    have h₁ := q.disk ht hc hp hx
    have ha : 2*η*2^6 ≤ 1/64 := by linarith [q.small,q.upper,q.fine.base.error.err]
    exact (Scene.rotate_ratio (C:=C) (φ:=copyAngle s r φ) _ hN ha h₀ h₁ hx i j k hs
      (fun o ho ho' => (hq o ho ho').symm)).trans (by linarith [q.small,q.fine.base.error.err])
  intro z hx hy ht'
  rw [q.rotated_eq hN hz,norm_mul,q.unit hN hz,mul_one]
  exact q.away hN ht hc hp z hx hy ht'

theorem perturbed (hs : 128*(1+Real.pi*P.W) ≤ γ*Fintype.card (Point N))
    (hg : 4*γ ≤ 1/1000000) (hr : ∀ o, (θ₀ o).im = 0) (ht : ∀ o, |(φ o).im| ≤ 1)
    (hc : clear C) (i j k : Point N) (ha : ∀ o, o ≠ i → θ₀ o = φ o)
    (hq : ∀ o, o ≠ j → o ≠ k → C o = none) :
    ‖P.sample φ C / P.sample θ₀ (noneAt N) / P.adjustment θ₀ φ C - 1‖ ≤ 32848*γ := by
  have hz : ∀ o, |(θ₀ o).im| ≤ 1 := by simp [hr]
  have hγ := q.pos
  have hh := cross_projection h hu hw P.ρ (β:=P.β) (τ₀:=P.v) (κ:=P.κ₀)
    (m₀:=P.m) (c:=P.a*P.F) q.span (by positivity) hg
    (hs.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))) (P.radius hN)
    (fun θ ht ψ he => by
      rw [← P.none_line]
      exact q.wide_band hN (by simp [ht]) he)
    hr (q.positive hN hz) (fun ψ he => by
      rw [← P.none_line]
      exact q.line_away hN hz none_clear he)
  rw [show 32848*γ = 8212*(4*γ) by ring]
  apply hh φ C (P.adjustment θ₀ φ C)
  intro ψ he
  rw [← P.none_line]
  exact q.turned_close hN hz ht hc he i j k ha hq

end Settings

end Tide

end Atlas

end Exciton
