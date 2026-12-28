module

public import Exciton.Knob

/-! One canonical slope and the sum of independent bond changes. -/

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

variable {l l' : R → ℝ}

namespace Budget
variable {D}
variable (q : D.Budget G α g m p K d γ b β t)
include q

theorem move [Nonempty T] (hl : ∀ e, |l e| ≤ 2) (r : R) (u : ℝ) (hu : |u| ≤ 1) :
    let M := D.thermal (bundle α (dial g l) 0) β t
    u * Thermal.mean M (sectionAt Z m m) ((-β*t) • link g 0 r) ≤
      spotCost p K d β γ (3*b) t * massOf (sectionAt Z m m) M := by
  classical
  let l' := fun e => l e + if e = r then u else 0
  have h₁ (e : R) : |l e| ≤ 3 := (hl e).trans (by norm_num)
  have h₂ (e : R) : |l' e| ≤ 3 := by
    refine (abs_add_le ..).trans ?_
    split
    · linarith [hl e]
    simp only [abs_zero,add_zero]; exact h₁ e
  have hs (e : R) (he : e ≠ r) : l' e = l e := by simp [l',he]
  have he := q.local_change h₁ h₂ hs
  dsimp only at he
  rw [D.dial_difference,sum_eq_single r] at he
  · simpa only [l',ite_true,add_sub_cancel_left,map_smul,smul_eq_mul] using he
  · exact fun e _ hn => by rw [hs _ hn,sub_self,zero_smul]
  simp

theorem slope [Nonempty T] (hl : ∀ e, |l e| ≤ 2) (r : R) :
    let M := D.thermal (bundle α (dial g l) 0) β t
    |Thermal.mean M (sectionAt Z m m) ((-β*t) • link g 0 r)| ≤
      spotCost p K d β γ (3*b) t * massOf (sectionAt Z m m) M := by
  intro M
  refine abs_le.mpr ⟨neg_le.mp ?_,?_⟩
  · simpa using q.move hl r (-1) (by simp)
  simpa using q.move hl r 1 (by simp)

theorem log_bound [Nonempty T] (hl : ∀ e, |l e| ≤ 2) (l' : R → ℝ) :
    D.packet α (dial g l) 0 m β t ≤
      Real.exp (spotCost p K d β γ (3*b) t * ∑ r, |l r - l' r|) *
        D.packet α (dial g l') 0 m β t := by
  let M := D.thermal (bundle α (dial g l) 0) β t
  let N := D.thermal (bundle α (dial g l') 0) β t
  let P := sectionAt Z m m
  let C := spotCost p K d β γ (3*b) t
  let y := C * ∑ r, |l r - l' r|
  have h : Thermal.mean M P (M-N) ≤ y * massOf P M := by
    rw [show M-N = _ from D.dial_difference α g l' l 0 β t,map_sum]
    unfold y
    rw [Finset.mul_sum,Finset.sum_mul]
    refine sum_le_sum fun r _ => ?_
    rw [map_smul,smul_eq_mul,mul_comm C,mul_assoc]
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (q.slope hl r) (abs_nonneg _))
  have hh := peierls (show M.IsHermitian from D.thermal_adj (bundle_adj _ _ _) _ _)
    (show N.IsHermitian from D.thermal_adj (bundle_adj _ _ _) _ _) (section_cut Z m m)
    (D.thermal_keep α (dial g l) 0 β t m) y
  change massOf P M ≤ Real.exp y * massOf P N
  apply le_trans _ hh
  rw [← neg_sub M N,map_neg]
  unfold P at *
  linarith only [h]

end Budget
end Layout

end Embed

end Exciton
