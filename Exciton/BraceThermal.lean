module

public import Exciton.StrandStable
public import Exciton.EncloseQuota

/-! A common microscopic hopping threshold for a whole positive interval of exchange times. -/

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

variable {a₀ T₀ : ℝ}

def limitHop (h : Wide s r) {U w : ℝ} (hu : 0 < U) (hw : 0 < w) (d : Bool)
    (a₀ a₁ ε : ℝ) :=
  let γ := thresholdOf (plan h hu hw d).piece
  let k := incidenceBound (side s r (d:=d))
  min (allowedDew k γ (4*k) (a₁*U) ε) (min 1 (a₀*U*γ*ε))

theorem limitHop_pos (d : Bool) (ha : 0 < a₀) (a₁ : ℝ) (he : 0 < ε) :
    0 < limitHop h hu hw d a₀ a₁ ε := by
  have hg := Embed.threshold_pos (plan h hu hw d).piece
  exact lt_min (allowed_pos _ hg (by positivity) _ he) (lt_min zero_lt_one (by positivity))

theorem thermal (ha : 0 < a₀) (he : 0 < ε) (hx : D.a ∈ Set.Icc a₀ a₁)
    (hf : D.F ∈ Set.Icc 0 T₀) (ht : D.β*D.v^2 = D.a*U)
    (hv : |D.v| ≤ limitHop h hu hw d a₀ a₁ ε) :
    D.controlled (a₁*U) (a₁*T₀) ε := by
  have h₀ := ha.trans_le hx.1
  have hβ := pos_of_mul_pos_left (ht.symm ▸ mul_pos h₀ hu : 0 < D.β*D.v^2) (sq_nonneg _)
  have hl : a₀*U ≤ D.β*D.v^2 := by rw [ht]; exact mul_le_mul_of_nonneg_right hx.1 hu.le
  have hb := Embed.threshold_pos (plan h hu hw d).piece
  have hp := le_min_iff.mp hv
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hp.2
  refine ⟨hβ.le,he,by rw [ht]; exact mul_le_mul_of_nonneg_right hx.2 hu.le,hp.1,
    thermal_small hb (mul_pos ha hu) hl he h₁ h₂,?_⟩
  rw [bias,norm_div,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg h₀.le hf.1),
    Complex.norm_ofNat,add_halves]
  exact mul_le_mul hx.2 hf.2 hf.1 (h₀.le.trans hx.2)

end Scene

end Atlas

end Exciton
