module

public import Exciton.CoveBudget

/-! Pointwise comparison of projected tails for the real and charged readings. -/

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

variable {Z₀ M₀ C₀ : Wind N → ℝ} {S₀ : Wind N → Prop}

theorem Front.pieces (h : Front A a x y c₀ d₀ V f₀) (hr : Outlook A a x y n r₀ F₁ F₂ X)
    (hs : SignalBound (whole A N) S₀ r₀ Z₀ M₀ C₀) (hz : 0 ≤ Z₀ 0)
    (σ : I → Label) (T : Tail L J) (z : J × (ι → ℤ))
    (hp : Admissible A c₀ d₀ (remnant A Λ T z))
    (hq : S₀ (Bath.total V σ + remnant A Λ T z)) :
    share A Λ V f₀ T Z₀ σ z ≤ 32 * pieceCost A Λ T d₀ n σ z * Z₀ 0 ∧
    |share A Λ V f₀ T C₀ σ z| ≤ 32 * pieceCost A Λ T d₀ n σ z * (r₀ 0*Z₀ 0) := by
  let p := remnant A Λ T z
  let q := Bath.total V σ + p
  let B := exp (T.fee z.1 - Bath.total f₀ σ)
  let Z := exp (-(‖whole A N q‖^2)/3)
  let H := exp (nearCost d₀ σ)*exp (T.tiltFee n z.1 - T.fee z.1 + 1 + ‖whole A N p‖^2/32)
  have hu : B*(3*H*Z) ≤ 32 * pieceCost A Λ T d₀ n σ z := h.budget σ T z hp n
  have hb : 0 ≤ B := (exp_pos _).le
  have hv : 0 ≤ Z := (exp_pos _).le
  have ht : 1 ≤ H := by
    classical
    apply one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr (cost_nn_near ..))
    rw [one_le_exp_iff,Tail.tiltFee]
    split <;> linarith only [sq_nonneg ‖whole A N p‖,Nat.cast_nonneg (α:=ℝ) n]
  have hx : Z₀ q ≤ Z*Z₀ 0 := hs.decay _ hq
  have hj : r₀ (whole A N q) ≤ H*r₀ 0 := by
    unfold H
    rw [mul_assoc]
    exact (hr.all_near h.g h.near h.blank σ p).trans (mul_le_mul_of_nonneg_left
      (hr.terminal T Λ z) (exp_pos _).le)
  constructor
  · have hh : B*Z ≤ B*(3*H*Z) := mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left hv (by linarith only [ht])) hb
    exact (mul_le_mul_of_nonneg_left hx hb).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hh.trans hu) hz)
  change |B*C₀ q| ≤ _
  rw [abs_mul,abs_of_nonneg hb]
  have hi := (hs.shift _ hq).trans (mul_le_mul_of_nonneg_left hx
    (mul_nonneg (by norm_num) (hr.amp.nn _)))
  apply (mul_le_mul_of_nonneg_left (hi.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hj (by norm_num)) (mul_nonneg hv hz))) hb).trans
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hu (mul_nonneg (hr.amp.nn 0) hz))

end Exciton.Boreas.Vortex
