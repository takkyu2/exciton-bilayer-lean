module

public import Exciton.FrozenQuota

/-! Uniformly bounded walks between the local spins, allowing a stationary step. -/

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

omit [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z] in
theorem band_walk (a : T) (P : D.Spin a → ℕ → Prop)
    (i j : D.Spin a) (hi : i.val ≤ j.val + k) (hj : j.val ≤ i.val + k)
    (he : P j n)
    (hs : ∀ v u : D.Spin a, ∀ l, l < n+k → v.val ≤ u.val+1 → u.val ≤ v.val+1 →
      P v l → P u (l+1)) :
    P i (n+k) := by
  induction k generalizing i with
  | zero =>
    have h : i = j := Subtype.ext (by omega)
    rwa [h,add_zero]
  | succ k ih =>
    by_cases h₁ : i.val ≤ j.val + k
    · by_cases h₂ : j.val ≤ i.val + k
      · exact hs i i (n+k) (by omega) (by omega) (by omega)
          (ih i h₁ h₂ fun v u l h => hs v u l (by omega))
      have hlo := band_lo i
      have hhi := band_hi j
      let b : D.Spin a := ⟨i.val+1,mem_Icc.mpr (by omega)⟩
      have hb : b.val = i.val+1 := rfl
      exact hs b i (n+k) (by omega) (by omega) (by omega)
        (ih b (by omega) (by omega) fun v u l h => hs v u l (by omega))
    have hlo := band_lo j
    have hhi := band_hi i
    let b : D.Spin a := ⟨i.val-1,mem_Icc.mpr (by omega)⟩
    have hb : b.val = i.val-1 := rfl
    exact hs b i (n+k) (by omega) (by omega) (by omega)
      (ih b (by omega) (by omega) fun v u l h => hs v u l (by omega))

omit [DecidableEq T] [Fintype Z] [DecidableEq Z] in
theorem margin_positive [Nonempty T] (hm : D.margin m p) : 0 < m := by
  have he := (Fintype.card_pos (α:=T)).trans_le hm.1
  by_contra! hn
  rw [Nat.sub_eq_zero_of_le (show m ≤ D.first by omega),mul_zero] at he
  omega

end Layout

end Embed

end Exciton
