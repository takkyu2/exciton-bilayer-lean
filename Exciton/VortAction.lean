module

public import Exciton.VortUnits
public import Exciton.AvensWrap

/-! Absolute bounds on a periodic, even perturbation from its mixed difference estimates. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

open Real Solis
variable {D R Λ : ℝ} {A : ι → ℝ}

variable {Q : ι → Arc} {B : ℕ} {α : ℝ} {φ : Wind N → ℝ} {p : Wind N}

open Filter
variable {d k : ℝ} {K : ι → ℝ}

open Glaze
variable {α β γ : ℝ} {F : (Edge N → ℝ) → ℝ} {r₀ : ι → ℝ}

open MeasureTheory
variable {P : ι → ℕ} {ρ : ι → ℝ}

def tolerance := (1:ℝ)/10^30

theorem tolerance_pos : 0 < tolerance := by unfold tolerance; positivity

structure LocalAction (F : (Edge N → ℝ) → ℝ) : Prop where
  even : ∀ x, F (-x) = F x
  turns : ∀ x i, F (x+Pi.single i (2*π)) = F x
  mixed : Knots.FlatBound F (rawMatrix N ι tolerance)

theorem LocalAction.bounded (h : LocalAction F) :
    ∃ k, ∀ x, |F x| ≤ k := by
  let M : ℝ := Fintype.card (Edge N)
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hu (i j : Edge N) : rawMatrix N ι tolerance i j ≤ 1 :=
    (mul_le_of_le_one_right tolerance_pos.le (Trails.fall_le _ _)).trans (by norm_num [tolerance])
  have hr (i : Edge N) : ∑ j, rawMatrix N ι tolerance i j ≤ M := by
    simpa [M] using sum_le_sum (s:=univ) (fun j _ => hu i j)
  have hc (j : Edge N) : ∑ i, rawMatrix N ι tolerance i j ≤ M := by
    simpa [M] using sum_le_sum (s:=univ) (fun i _ => hu i j)
  refine ⟨4*M*(M*2)+|F 0|,fun x => ?_⟩
  have he := h.mixed.chord h.even h.turns hM
    (fun _ _ => mul_nonneg tolerance_pos.le (Trails.fall_nn ..)) hr hc x
  have hs : ∑ i, (1-cos (x i)) ≤ M*2 := by
    simpa [M] using sum_le_sum (s:=univ) (fun i _ => show 1-cos (x i) ≤ 2 by
      linarith only [neg_one_le_cos (x i)])
  linarith only [abs_sub_abs_le_abs_sub (F x) (F 0),he,
    mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 4*M)]

omit [DecidableEq ι] in
theorem small_bill (hd : Fintype.card ι ≤ 3) :
    65 * (1/10^6:ℝ) + 65 * rowBill ι ι tolerance ≤ 1/64 := by
  have h₁ : exp 20 ≤ (3:ℝ)^20 := by
    rw [show (20:ℝ) = (20:ℕ)*1 by norm_num,exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith only [Real.exp_one_lt_d9]) _
  have h₂ : (Fintype.card ι:ℝ) ≤ 3 := by exact_mod_cast hd
  unfold rowBill tolerance
  refine le_trans ?_ (show 65 * (1/10^6:ℝ) + 65 * (1/10^30 * 3^20 * 3 * 15^3) ≤ 1/64 by norm_num)
  gcongr
  norm_num

omit [DecidableEq ι] [Fintype ι] in
theorem deep_fee (hd : ∀ i, 10^21 ≤ (Q i).depth) (i : ι) :
    8 / (Q i).depth ≤ 1/10^6 := by
  rw [div_le_iff₀ (Q i).data.dpos]
  linarith only [hd i]

end Exciton.Boreas.Vortex
