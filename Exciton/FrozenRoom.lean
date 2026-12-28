module

public import Exciton.FrozenTransfer

/-! Counting the accessible local spin transitions conditional on arbitrary exact patch data. -/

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
theorem held_electrons (M : Mat (Fock Z)) (m : ℕ) (Q : Mat (Fock Z)) (hh : Cut (partAt m Q)) :
    mean M (partAt m Q) (species (Magnet.mass Z) false) =
      m * massOf (partAt m Q) M := by
  change massOf _ M = _
  have he : species (Magnet.mass Z) false * partAt m Q = (m:ℝ) • partAt m Q := by
    rw [partAt,← Matrix.mul_assoc,electron_total,Matrix.smul_mul]
  rw [Matrix.mul_assoc,he,Matrix.mul_smul,hh.square,
    massOf,massOf,Matrix.mul_smul,trace_smul,Complex.smul_re,smul_eq_mul]

omit [DecidableEq T] in
theorem held_down (hK : ∀ a, Fintype.card (D.piece a).X ≤ K) (ha : M.IsHermitian) (h : D.Held M Q s) (m : ℕ) :
    (((m+1:ℕ):ℝ)-D.first) * massOf (partAt (m+1) Q) M ≤
      K * (mean M (partAt (m+1) Q) (D.movableSum (m+1) m) + mean M (partAt (m+1) Q) D.faults) := by
  have ht := sum_le_sum (s:=univ) fun a _ => D.down_room (hK a) m
  rw [sum_sub_distrib,← sum_smul,← Nat.cast_sum,← Finset.smul_sum,sum_add_distrib,D.sizes] at ht
  have hh := mean_mono ha (h.part (m+1)) ht
  rw [map_sub,held_electrons M _ Q (h.part _),map_smul,mean_one M (h.part _),map_smul,map_add,
    smul_eq_mul,smul_eq_mul,← sub_mul] at hh
  exact hh

omit [DecidableEq T] in
theorem held_up (hK : ∀ a, Fintype.card (D.piece a).X ≤ K) (ha : M.IsHermitian) (h : D.Held M Q s) (m : ℕ) :
    ((D.last:ℝ)-m) * massOf (partAt m Q) M ≤
      K * (mean M (partAt m Q) (D.movableSum m (m+1)) + mean M (partAt m Q) D.faults) := by
  have ht := sum_le_sum (s:=univ) fun a _ => D.up_room (hK a) m
  rw [sum_sub_distrib,← sum_smul,← Nat.cast_sum,← Finset.smul_sum,sum_add_distrib,D.sizes] at ht
  have hh := mean_mono ha (h.part m) ht
  rw [map_sub,held_electrons M _ Q (h.part _),map_smul,mean_one M (h.part _),map_smul,map_add,
    smul_eq_mul,smul_eq_mul,← sub_mul] at hh
  exact hh

omit [DecidableEq T] in
theorem held_ready [Nonempty T] (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (ha : M.IsHermitian) (h : D.Held M Q s) (hm : D.margin m p)
    (hk : m = k+1 ∨ k = m+1) :
    Fintype.card T * massOf (partAt m Q) M ≤
      ((p:ℝ)*K)*(mean M (partAt m Q) (D.movableSum m k) + mean M (partAt m Q) D.faults) := by
  obtain ⟨hl,hu⟩ := D.margin_in hm
  have hn := mass_ge (h.part m) ha
  rw [mul_assoc (p:ℝ)]
  rcases hk with rfl|rfl
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (D.held_down hK ha h k) (Nat.cast_nonneg _))
    rw [← mul_assoc,← Nat.cast_sub hl]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm.1) hn
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (D.held_up hK ha h m) (Nat.cast_nonneg _))
    rw [← mul_assoc,← Nat.cast_sub hu]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm.2) hn

end Layout

end Embed

end Exciton
