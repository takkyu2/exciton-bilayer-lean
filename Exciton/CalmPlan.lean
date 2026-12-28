module

public import Exciton.CalmVolume

/-! Choose a fixed interval in the rescaled inverse temperature before all microscopic cutoffs and all boxes. -/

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

open Reservoir
variable {ω b₀ b₁ δ₀ y K ε η γ v : ℝ}

open Defect
variable {L m₀ : ℕ} {θ₀ : Point N → ℂ}

variable {m : ℕ} {ξ χ : Point N → ℝ}

structure SettingsFor (s R : ℕ) (tol : ℝ) where
  T : ℕ
  ε : ℝ
  γ : ℝ
  b : ℝ
  res : 0 < T
  cost : 40000000 * (2 * Real.pi / T)^2 ≤ ε
  eps : 0 < ε
  mode : 0 < γ
  small : 4*γ ≤ 1/1000000
  globalErr : (10^27)*γ ≤ tol
  localErr : 65696*γ ≤ tol
  shift : 16424*γ ≤ ε
  radius : (R:ℝ)^2 * (3*ε) + 8212*γ ≤ 1/2
  start : 1 ≤ b
  temps : ∀ a, b ≤ a → 65696*γ + Real.log T ≤ ε * strengthScale s a
  stiff : ∀ a, b ≤ a → 1/tol ≤ strengthScale s a

theorem choose_settings (s R : ℕ) [NeZero s] (he : 0 < ε) : Nonempty (SettingsFor s R ε) := by
  let δ := 1 / (12*((R:ℝ)^2+1))
  have hd : 0 < δ := by unfold δ; positivity
  have hR : (R:ℝ)^2 * (3*δ) ≤ 1/4 := by
    unfold δ
    field_simp
    linarith
  let g := min (min (ε / (10^27)) (δ/16424)) (1/4000000)
  have hg : 0 < g := by unfold g; positivity
  have hg₁ : g ≤ ε/(10^27) := (min_le_left ..).trans (min_le_left ..)
  have hg₂ : g ≤ δ/16424 := (min_le_left ..).trans (min_le_right ..)
  have hg₃ : g ≤ 1/4000000 := min_le_right ..
  obtain ⟨T,hT,ht⟩ := resolution hd 40000000
  have hs : 0 < (s:ℝ) := by exact_mod_cast NeZero.pos _
  let k := max (1/ε) ((65696*g + Real.log T)/δ)
  let b := max 1 (k*(1024*s))
  have hl (a : ℝ) (ha : b ≤ a) : k ≤ strengthScale s a :=
    (le_div_iff₀ (by positivity : 0 < 1024*(s:ℝ))).mpr ((le_max_right ..).trans ha)
  refine ⟨⟨T,δ,g,b,hT,ht,hd,hg,by linarith,by linarith,by linarith,by linarith,
    by linarith,le_max_left ..,?_,fun a ha => (le_max_left ..).trans (hl a ha)⟩⟩
  intro a ha
  rw [mul_comm δ]
  exact (div_le_iff₀ hd).mp ((le_max_right ..).trans (hl a ha))

end Atlas

end Exciton
