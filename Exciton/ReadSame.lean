module

public import Exciton.ReadSignals

/-! Changing a measured letter only changes defect weights whose support contains that register. -/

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

variable (B' : Point N → Option Letter)

theorem same_letter (ho : B o = B' o) :
    measured D κ B t₀ θ l₀ S o = measured D κ B' t₀ θ l₀ S o := by
  simp only [measured,readings,observe,spineId,ho]

theorem same_defect (ho : B o = B' o) (v : ℝ) :
    mismatch D κ B t₀ θ l₀ S v o = mismatch D κ B' t₀ θ l₀ S v o := by
  rw [mismatch,mismatch,same_letter D κ B t₀ θ l₀ S B' ho,lead,lead,ho]

theorem weight_ext {E I : Type} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
    {Ne : I → Finset E} {β : E → ℂ} {α : I → E → ℂ} {R R' : Finset E → I → ℂ}
    {b b' : I → ℂ} {J : Finset I} (he : ∀ S, ∀ i ∈ J, R S i = R' S i)
    (hb : ∀ i ∈ J, b i = b' i) :
    unitize (Census.weight Ne β α R) b J = unitize (Census.weight Ne β α R') b' J := by
  rw [unitize,unitize,prod_congr rfl hb]
  refine congrArg (· / ∏ i ∈ J, b' i) ?_
  rw [Census.weight,Census.weight]
  refine congrArg (· / freeClocks β α (nearby Ne J)) ?_
  exact sum_congr rfl fun S _ => congrArg ((∏ p ∈ S, pulse β α J p) * ·) (prod_congr rfl (he S))

theorem same_set (ha : ∀ o ∈ A, B o = B' o) (a F : ℝ) (n : ℕ) :
    activeSet h hu hw ρ B t₀ θ l₀ a F n A = activeSet h hu hw ρ B' t₀ θ l₀ a F n A := by
  unfold activeSet blemish
  apply weight_ext
  · intro S o ho
    exact same_defect _ _ _ _ _ _ _ _ (ha o ho) _
  intro o ho
  simp only [lead,ha o ho]

end Atlas

end Exciton
