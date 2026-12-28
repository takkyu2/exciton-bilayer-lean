module

public import Exciton.FrozenPrice

/-! Canonical weight of a specified spin pattern on the cut region relative to the original, uncut interacting array. -/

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

variable {Q : Mat (Fock Z)}

def patternFloor (p K d : ℕ) (γ b x : ℝ) (n : ℕ) :=
  budgetFloor p K d γ b x (n*(K+1)) / release p K d γ b x n

theorem patternFloor_pos (p K d : ℕ) (γ b x : ℝ) (n : ℕ) :
    0 < patternFloor p K d γ b x n := div_pos (floor_pos ..) (release_pos ..)

theorem pattern_anti (p K d : ℕ) (b : ℝ) (hg : 0 < γ) (hx : 0 ≤ x) :
    Antitone (patternFloor p K d γ b x) := by
  intro l r h
  unfold patternFloor
  refine (div_le_div_of_nonneg_right (floor_anti p K d b hg hx (Nat.mul_le_mul_right (K+1) h))
    (release_pos ..).le).trans (div_le_div_of_nonneg_left (floor_pos ..).le (release_pos ..) ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (Real.one_le_exp_iff.mpr
    (mul_nonneg (ceiling_pos ..).le (by positivity))) h) (by norm_num)

theorem Budget.frozen_mass [Nonempty T] {D : Layout T Z U} (q : D.Budget G α g m p K d γ b β t)
    (hn : s.card ≤ n) (hs : 2*(p*K)*n ≤ Fintype.card T)
    (hc : affordable p K d γ b β t (n*(K+1))) (u : D.Config) :
    patternFloor p K d γ b (β*t^2) n * D.packet α g 0 m β t ≤
      massOf (partAt m (D.units s u u)) (D.thermal (mute (incident G s) (bundle α g 0)) β t) := by
  let J := incident G s
  let f := dial g (silence α J)
  have he : mute J (bundle α g 0) = bundle α f 0 := mute_eq g α J 0
  have ht (a) (ha : a ∈ s) : D.still (D.thermal (bundle α f 0) β t) a := by
    rw [← he]
    exact fun i j => D.isolated_unit q.route ha i j β t
  have hl := (q.silenced J).fixed_levels ht ((Nat.mul_le_mul_left _ hn).trans hs)
    (hc.mono q.temp q.gap.1 (Nat.mul_le_mul_right _ hn)) u
  have hp : 0 ≤ D.packet α g 0 m β t :=
    mass_ge (section_cut ..) (D.thermal_adj (bundle_adj α g 0) _ _)
  have hβ := q.temp
  rw [he]
  refine (mul_le_mul_of_nonneg_right (pattern_anti p K d b q.gap.1 (by positivity) hn) hp).trans
    (le_trans ?_ hl)
  rw [patternFloor,div_mul_eq_mul_div,div_le_iff₀ (release_pos ..),mul_assoc,mul_comm
    (D.packet α (dial g (silence α J)) 0 m β t)]
  exact mul_le_mul_of_nonneg_left (q.restore s) (floor_pos ..).le

end Layout

end Embed

end Exciton
