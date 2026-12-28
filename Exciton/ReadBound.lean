module

public import Exciton.ReadStream
public import Exciton.DeskUnit

/-! Sitewise angular replacement with the exact number selector and an optional observation. -/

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

def display (v₂ : ℝ) (o : Point N) (e : Event N) :=
  nameOf v₂ κ (θ (spineId s r o)) (hear o e)

def lead (v₂ : ℝ) (o : Point N) :=
  nameOf v₂ κ (θ (spineId s r o)) (B o) * bareRead D t₀ (spineId s r o)

def mismatch (v₂ : ℝ) (o : Point N) :=
  measured D κ B t₀ θ l₀ S o -
    lead D κ B t₀ θ v₂ o * ∏ p ∈ S, display κ θ v₂ o p.2

omit [∀ (i : Axis d), NeZero (N i)] in
theorem tag_commutes (s r : ℕ) [NeZero s] [NeZero r] (o : Point N) :
    Commute (mag (Fan.count (Arm d) r)) (numberTag loadAt t₀ (spineId s r o)) := by
  unfold Commute SemiconjBy
  ext i j
  rw [numberTag,mul_diagonal,diagonal_mul,mag_entry]
  by_cases hij : i=j
  · subst j; exact mul_comm ..
  simp [hij]

include hN in
theorem mismatch_bound (o : Point N) (t : ℂ) (hn : 0 < n') (hl : Whole l₀)
    (hz : |(θ (spineId s r o)).im| ≤ 1)
    (he : 0 ≤ ε) (hw' : Zone (Fan.count (Arm d) r) v₂ g κ) (hv : 1 ≤ v₂)
    (ha : AccurateAt (D (spineId s r o)) v₂ κ ε) :
    ‖mismatch D κ B t θ l₀ S v₂ o‖ ≤
      ‖(exp (D (spineId s r o))).trace‖ *
      (‖numberTag loadAt t (spineId s r o)‖ * (6144^(effort (B o) + ∑ p ∈ S, effort (hear o p.2)) * delayConstant ε)) := by
  have hh := tick_free hw' hv ha he _ (stream_duration l₀ (B o) (hear o) S hl hn)
    (stream_valid l₀ (B o) (hear o) S) (tag_commutes t s r o) hz
  rw [stream_count _ _ _ _ hl,stream_mass _ _ _ _ hl] at hh
  rw [mismatch,tree_word hN,lead,bareRead,mul_right_comm]
  exact hh

end Atlas

end Exciton
