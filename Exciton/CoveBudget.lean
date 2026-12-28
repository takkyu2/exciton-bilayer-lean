module

public import Exciton.CoveWork

/-! An explicit summable envelope valid for every nearby sign choice and winding number. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Glaze MeasureTheory Filter Topology Real
variable {A : ι → ℝ} {Λ D R α β γ ε : ℝ} {φ ψ f g : Wind N → ℝ}
    {p w : Wind N} {l₀ : List (Wind N)} {B : ℕ}

variable {F : List (ℕ × Packet N)} {L : List (Packet N)}
    {a : ι} {c : Row F → Point N} {e : Row F → Edges N} {J : Type} [Fintype J]

variable {I : Type} [Fintype I] {d₀ : I → ℕ} {V : I → Label → Wind N}
    {f₀ : I → Label → ℝ} {c₀ : I → Point N}
    {T : Tail L J} {σ : I → Label} {r₀ : Wind N → ℝ}

variable {F₁ F₂ : ℕ → Finset (Point N)} {k : ℕ} {τ : Label}
    {z₀ : J × (ι → ℤ)}

def remnant (A : ι → ℝ) (Λ : ℝ) (T : Tail L J) (z : J × (ι → ℤ)) :=
  lattice A Λ (T.field A Λ) z

def comet (A : ι → ℝ) (Λ : ℝ) (T : Tail L J) (n : ℕ) (z : J × (ι → ℤ)) :=
  exp (T.tiltFee n z.1 - ‖whole A N (remnant A Λ T z)‖^2/8)

def pieceCost (A : ι → ℝ) (Λ : ℝ) (T : Tail L J) (d₀ : I → ℕ) (n : ℕ)
    (σ : I → Label) (z : J × (ι → ℤ)) := exp (-nearDrop d₀ σ)*comet A Λ T n z

def share (A : ι → ℝ) (Λ : ℝ) (V : I → Label → Wind N) (f₀ : I → Label → ℝ)
    (T : Tail L J) (f : Wind N → ℝ) (σ : I → Label) (z : J × (ι → ℤ)) :=
  exp (T.fee z.1 - Bath.total f₀ σ) * f (Bath.total V σ + remnant A Λ T z)

theorem Front.budget (h : Front A a x y c₀ d₀ V f₀) (σ : I → Label)
    (T : Tail L J) (z : J × (ι → ℤ)) (hp : Admissible A c₀ d₀ (remnant A Λ T z)) (n : ℕ) :
    let p := remnant A Λ T z
    let E := ‖whole A N p‖^2
    let H := ‖whole A N (Bath.total V σ + p)‖^2
    exp (T.fee z.1 - Bath.total f₀ σ) * (3 *
      (exp (nearCost d₀ σ) * exp (T.tiltFee n z.1 - T.fee z.1 + 1 + E/32)) *
      exp (-H/3)) ≤ 32*pieceCost A Λ T d₀ n σ z := by
  intro p E H
  have hh := h.work σ hp
  have ht : 3*exp 2 ≤ 32 := by
    rw [show (2:ℝ) = (2:ℕ)*1 by norm_num,exp_nat_mul]
    nlinarith only [exp_one_lt_d9,exp_pos 1]
  unfold pieceCost comet
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (by positivity))
  rw [mul_assoc 3,mul_left_comm _ 3]
  simp only [mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 3)
  rw [exp_le_exp]
  unfold E H p
  linarith only [hh]

end Exciton.Boreas.Vortex
