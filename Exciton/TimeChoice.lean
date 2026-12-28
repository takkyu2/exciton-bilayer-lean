module

public import Exciton.StripeBound
public import Exciton.WallLimit

/-! A bounded interval for the width of each slice, for arbitrarily large total inverse temperature. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β : ℝ}
variable {π : Z → T} {G : Links T ι} {g : Net Z R} {a : T} {i j : ι}
    {α : R → ι} {r : R} {θ : R → ℝ} {S : Mat (Finset Z)} {W : Mat (Fock Z)}

namespace Layout
variable (D : Layout T Z U)
variable {c : T}
variable {s : Finset T}
variable {M N : Mat (Fock Z)} {H H' : Mat D.Config}
variable {δ ϕ : ι → ℝ}
open Defect
variable {m k : ℕ} {ν η : ℝ}
variable {w x : ℝ} {V : ι → Mat (Fock Z)}
variable {K : ℕ}
variable {L p n : ℕ} {y : ℝ}

open Thermal
variable {u v τ : ℝ}
variable {C : ℝ}

variable {f : ℝ → ℝ → ℝ} {μ : ℝ}

variable {z : T → ℂ} {r₀ : ℝ}

variable {l : ι → ℂ}

open Expansion

open Ribbon Cascade
variable {M₀ : Mat (Fock Z)} {b' : ℝ}
variable {z' : Fin n → T → ℂ} {V' : Fin n → ι → Mat (Fock Z)}
    {q : Fin n → Finset T}

def overhead (p K d : ℕ) (γ b : ℝ) :=
  (4:ℝ)^K + 4*K*(fare p K d 0 γ b 0 + 1)

def ratePart (p K d : ℕ) (γ b C : ℝ) :=
  4*K*slopePart p K d γ b 1 + toll γ C 1

theorem factor_cap (p K d : ℕ) (β γ b C t : ℝ) :
    Layout.factor K (fare p K d β γ b t + 1) β γ C t ≤
      Real.exp (overhead p K d γ b + β * ratePart p K d γ b C * t^2) := by
  have he : (4:ℝ)^K ≤ Real.exp ((4:ℝ)^K) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  rw [Layout.factor]
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  unfold tollPer overhead ratePart fare moveCost amount slopePart toll
  ring

theorem ratePart_ge (p K d : ℕ) (hg : 0 < γ) (b C : ℝ) : 0 ≤ ratePart p K d γ b C := by
  unfold ratePart slopePart toll
  positivity

theorem split_time {T₀ : ℝ} (ht : 0 < T₀) (hb : 2*T₀ ≤ β) :
    ∃ n : ℕ, ∃ τ : ℝ, (∃ k, 0 < k ∧ n = k+k) ∧ T₀ ≤ τ ∧ τ ≤ 2*T₀ ∧ β = n*τ := by
  let k := ⌊β/(2*T₀)⌋₊
  have hk : 0 < k := Nat.floor_pos.mpr ((one_le_div (by positivity)).mpr hb)
  have hl := (le_div_iff₀ (by positivity : 0 < 2*T₀)).mp
    (Nat.floor_le (a:=β/(2*T₀)) (div_nonneg (by linarith) (by positivity)))
  have hh := (div_lt_iff₀ (by positivity : 0 < 2*T₀)).mp (Nat.lt_floor_add_one (β/(2*T₀)))
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨k+k,β/((k+k:ℕ):ℝ),⟨k,hk,rfl⟩,?_,?_,(mul_div_cancel₀ β (by positivity)).symm⟩
  · rw [le_div_iff₀ (by positivity),Nat.cast_add]
    exact le_trans (le_of_eq (by ring : T₀*(k+k:ℝ) = k*(2*T₀))) hl
  rw [div_le_iff₀ (by positivity),Nat.cast_add]
  exact hh.le.trans (by nlinarith)

end Layout

end Embed

end Exciton
