module

public import Exciton.CovePhase
public import Exciton.VortChoose

/-! Uniform error bounds for the last scale and the electric source. -/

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

open Saddle
variable {ξ η : ℝ} {φ₀ : Wind N → ℝ} {Φ : ℝ → Wind N → ℝ} {C : ℝ → ℝ}
    {x₀ y₀ : Point N}


variable {u : Point N → ℝ} {q : Faces N} {b₀ : Edges N} {z₀ : Lines N} {b₁ : Point N → ι → ℝ}

omit [DecidableEq ι] in
theorem CoolingData.weak_source {K : ι → ℝ} (d : CoolingData K) (i : ι) :
    2*π/d.Λ ≤ electricRate / 10^59 := by
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (d.room i) 8)
    (by positivity : 0 ≤ 2*π)
  have hp := d.tuned.step i
  unfold Solis.period at hp
  rw [← Arc.power,hp] at h₁
  have h₂ := mul_le_mul_of_nonneg_right (d.ratios.hi i) d.low.positive.le
  rw [div_le_iff₀ d.low.positive]
  unfold electricRate
  linarith only [h₁,h₂,pi_pos]

def signalError (n : ℕ) := Boreas.gain 0 n / 10^12

theorem signalError_pos (n : ℕ) : 0 < signalError n :=
  div_pos (Boreas.gain_pos _ _) (by positivity)

theorem accumulated (n : ℕ) :
    upkeep^(n+1) * (((n:ℝ)+4) * Boreas.gain 0 n) ≤ 8 := by
  induction n with
  | zero => norm_num [upkeep]
  | succ n ih =>
    have he : Boreas.gain (0+1) (n+1) = Boreas.gain 0 n := by
      apply (sq_eq_sq₀ (Boreas.gain_pos _ _).le (Boreas.gain_pos _ _).le).mp
      rw [gain_sq,gain_sq,pow_succ _ n,pow_zero,pow_one]
      field_simp
    have hi := gain_inc 0 (n+1)
    rw [he] at hi
    rw [pow_succ _ (n+1),mul_assoc,Nat.cast_succ]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_pos upkeep_pos _).le) ih
    unfold upkeep
    linarith only [hi,mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) n),
      Boreas.gain_pos 0 (n+1),mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Boreas.gain_pos 0 (n+1)).le]

theorem mixed_error (h : n ≤ m) :
    upkeep^(n+1) * (2*(signalError m+2*((m+1:ℕ):ℝ)*(1000*signalError m))) ≤ 1/1000 := by
  have hh := signalError_pos m
  refine le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ upkeep_one (Nat.succ_le_succ h)) (by positivity)) ?_
  rw [Nat.cast_succ, Nat.succ_eq_add_one]
  unfold signalError
  have hu := mul_pos (pow_pos upkeep_pos (m+1)) (Boreas.gain_pos 0 m)
  linarith only [accumulated m,hu]

end Exciton.Boreas.Vortex
