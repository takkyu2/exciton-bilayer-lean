module

public import Exciton.ReadEvent
public import Exciton.BeatStream
public import Exciton.BeatStill

/-! Decomposing measurements of a clock selection into a tree word and independent tray traces. -/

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

def measured (o : Point N) :=
  readings D (shoot s r κ) loadAt (reader κ) t₀ θ (observe s r κ B) l₀ S (spineId s r o)

def bareRead (i : BlockId s r N) :=
  (exp (D i) * numberTag loadAt t₀ i).trace

include hN in
theorem tree_word (o : Point N) :
    measured D κ B t₀ θ l₀ S o =
      (numberTag loadAt t₀ (spineId s r o) * rotor (Fan.count (Arm d) r) κ
        (θ (spineId s r o)) *
        action (D (spineId s r o)) κ (stream l₀ (B o) (hear o) S)).trace := by
  rw [measured,readings,stream_action,← Matrix.mul_assoc]
  simp only [programAt,stepAt,shoot_local hN]
  rfl

theorem bank_reading (hl : Whole l₀) (hn : 0 < n') (o : Point N) (i : Rack d s r) :
    readings D (shoot s r κ) loadAt (reader κ) t₀ θ (observe s r κ B) l₀ S (bankId o i) =
      bareRead D t₀ (bankId o i) := by
  rw [readings,still D _ hl hn (shoot_clear κ o i),cutTag,bareRead]
  simp only [bankId,reader,observe,mul_one]
  rw [trace_mul_comm]

theorem joint_reading (hl : Whole l₀) (hn : 0 < n') :
    ∏ i, readings D (shoot s r κ) loadAt (reader κ) t₀ θ (observe s r κ B) l₀ S i =
    (∏ o, measured D κ B t₀ θ l₀ S o) *
      ∏ i : Point N × Rack d s r, bareRead D t₀ (bankId i.1 i.2) := by
  rw [Fintype.prod_sum_type]
  have hh (i : Point N × Rack d s r) :
      readings D (shoot s r κ) loadAt (reader κ) t₀ θ (observe s r κ B) l₀ S (.inr i) =
        bareRead D t₀ (bankId i.1 i.2) :=
    bank_reading D κ B t₀ θ l₀ S hl hn i.1 i.2
  simp only [hh]
  rfl

end Atlas

end Exciton
