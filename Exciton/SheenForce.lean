module

public import Exciton.SheenCost

/-! Volume-uniform control of the insertion response for arbitrary real displacements. -/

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

namespace Settings
variable {P : Tide h hu hw N} (q : P.Settings K ε η γ)
include q
include hN


variable (hp : phaseRoom ψ) (hg : 4*γ ≤ 1/1000000)
    (hs : 128*(1+Real.pi*P.W) ≤ γ*Fintype.card (Point N))

include hp hg

include hs

theorem indicated_small (t : Point N → ℝ) (i j : Point N) (b₁ b₂ : Bool)
    (u : ℝ) (hu' : |u| < 1/2) :
    ‖P.indicated hN (t+Pi.single j u) ψ (solo i b₁ b₂) - P.indicated hN t ψ (solo i b₁ b₂)‖ ≤
      65536*γ * ((1/2:ℝ)^distance i j + 1/Fintype.card (Point N)) * |u| := by
  let f := fun z : ℂ => motion (realLift t) j j z 0
  have hf (o : Point N) : Differentiable ℂ (f · o) := by
    unfold f motion
    split <;> fun_prop
  have hv (z : ℂ) (hz : z ∈ Knots.inner) : coverBand (f z) :=
    motion_strip (by simp [realLift]) j j hz Knots.origin
  have ha (z : ℂ) : ∀ o, o ≠ j → realLift t o = f z o := by
    intro o ho
    simp [f,motion,ho]
  let g := fun z => P.imprint hN (f z) ψ (solo i b₁ b₂)
  have hd : DifferentiableOn ℂ g Knots.inner :=
    (q.diff_gauge_arc hN hf hv (solo_clear i b₁ b₂) hp).div
      (q.diff_gauge_arc hN hf hv none_clear hp)
      (fun z hz => q.gauge_ne hN hp hg hs (hv z hz) j (ha z))
  have he (v : ℝ) : g v = P.indicated hN (t+Pi.single j v) ψ (solo i b₁ b₂) := by
    have h₀ : f v = realLift (t+Pi.single j v) := by
      have h₁ := motion_real t j j v 0
      rw [Complex.ofReal_zero,Pi.single_zero,add_zero] at h₁
      exact h₁
    rw [← q.imprint_eq hN,← h₀]
  have h₀ : g 0 = P.indicated hN t ψ (solo i b₁ b₂) := by simpa using he 0
  have hh : Set.MapsTo g (Metric.ball 0 (1/2))
      (Metric.closedBall (g 0) (32768*γ*((1/2:ℝ)^distance i j + 1/Fintype.card (Point N)))) := by
    intro z hz
    rw [Metric.mem_closedBall,dist_eq_norm,h₀]
    exact q.imprint_bound hN hp hs (hv z hz) (ha z) i b₁ b₂ hg
  have hh' := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hh
    (show (u:ℂ) ∈ Knots.inner from in_inner.mpr (by simpa using hu'))
  rw [he,h₀,dist_eq_norm,dist_zero_right,Complex.norm_real,Real.norm_eq_abs] at hh'
  exact hh'.trans_eq (by ring)

theorem indicated_force (t : Point N → ℝ) (i j : Point N) (b₁ b₂ : Bool) (u : ℝ) :
    ‖P.indicated hN (t+Pi.single j u) ψ (solo i b₁ b₂) - P.indicated hN t ψ (solo i b₁ b₂)‖ ≤
      65536*γ * ((1/2:ℝ)^distance i j + 1/Fintype.card (Point N)) * |u| := by
  let g := fun x => P.indicated hN x ψ (solo i b₁ b₂)
  have he : ∀ (x : Point N → ℝ) (v : ℝ), |v| < 1/2 →
      |‖g (x+Pi.single j v)-g t‖ - ‖g x-g t‖| ≤
        65536*γ*((1/2:ℝ)^distance i j+1/Fintype.card (Point N))*|v| := by
    intro x v hv
    refine (abs_norm_sub_norm_le ..).trans ?_
    rw [sub_sub_sub_cancel_right]
    exact q.indicated_small hN hp hg hs x i j b₁ b₂ v hv
  have ht := global_coordinate (g:=fun x => ‖g x-g t‖) he t u
  rw [sub_self,norm_zero,sub_zero,abs_of_nonneg (norm_nonneg _)] at ht
  exact ht

end Settings
end Tide

end Atlas

end Exciton
