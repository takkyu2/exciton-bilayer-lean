module

public import Exciton.ReadKnot

/-! First choose the local accuracy, uniformly on a bounded temperature interval, then choose the spin width. -/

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


open Clockwork
variable {n' m' : ℕ} {l₀ : List (Event N)} {θ : BlockId s r N → ℂ}

variable (D : ∀ i : BlockId s r N, Mat (Register i)) (κ : ℝ) (B : Point N → Option Letter)
  (t₀ : ℂ) (θ : BlockId s r N → ℂ) (l₀ : List (Event N)) (S : Finset (Beats (Event N) n'))
variable {v₂ g ε : ℝ}
open Census
open Filter Topology
variable {a : ℝ}
open Knots
variable {A L : Finset (Point N)} {η : ℝ}
open Reservoir
variable {t₁ C₁ : ℝ}

variable {ω b₀ b₁ δ y : ℝ}

theorem tight_possible (s : ℕ) (b₁ C : ℝ) (hη : 0 < η) (ht : η*2^6 ≤ 1/4) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a ≤ b₁, Tight s a C ε η := by
  let X := Real.exp (-(C^2)/4)
  let P := 6144*(4*6144^2)*Real.exp (4*volumeFee (1024*b₁/s))
  have hp : 0 < P := by unfold P; positivity
  have hx : 0 < X := Real.exp_pos _
  let ε := min (X/2) (η*X/(6*P))
  have he : 0 < ε := by unfold ε; positivity
  have h₀ : ε ≤ X/2 := min_le_left ..
  have h₁ : P*ε ≤ η*X/6 := by
    have hr := (le_div_iff₀ (show 0 < 6*P by positivity)).mp
      (show ε ≤ η*X/(6*P) from min_le_right ..)
    linarith
  have hl : X/2 ≤ arcFloor C ε := by
    change X/2 ≤ X-ε
    linarith
  refine ⟨ε,he,fun a ha => ⟨he.le,(half_pos hx).trans_le hl,hη.le,ht,?_⟩⟩
  have hh : Real.exp (4*volumeFee (1024*a/s)) ≤ Real.exp (4*volumeFee (1024*b₁/s)) := by
    unfold volumeFee
    gcongr
  have hq := mul_le_mul_of_nonneg_left hh
    (show 0 ≤ 6144 * delayConstant ε by unfold delayConstant; positivity)
  refine hq.trans ?_
  unfold P at h₁
  unfold delayConstant
  nlinarith [mul_le_mul_of_nonneg_left hl hη.le]

theorem tilt_threshold (d : Bool) (s : ℕ) [NeZero s] (hb : 0 < b₁) (hd : 0 < δ) :
    ∀ᶠ r : ℕ in atTop,
      1 ≤ Reservoir.cold b₁ 1 ((2*s:ℝ)^3) δ / (64*s) * Fan.count (Arm d) r := by
  let x := Reservoir.cold b₁ 1 ((2*s:ℝ)^3) δ / (64*s)
  have hs : (0:ℝ) < s := by exact_mod_cast NeZero.pos s
  have hx : 0 < x := by
    unfold x Reservoir.cold
    exact div_pos (div_pos hd (mul_pos (by positivity) (by positivity))) (by positivity)
  have ht : Tendsto (fun r => (Fan.count (Arm d) r:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Fan.count_increases (A:=Arm d))
  filter_upwards [ht.eventually (eventually_ge_atTop (1/x))] with r hr
  rw [mul_comm]
  exact (div_le_iff₀ hx).mp hr

end Atlas

end Exciton
