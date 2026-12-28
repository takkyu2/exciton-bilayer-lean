module

public import Exciton.PacketWalk

/-! A local criterion for transfer between the diagonal canonical sectors of an arbitrary generator. -/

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

variable {A : Mat (Fock Z)}

/-- Local energy and transfer hypotheses independent of how the interactions are split. -/
structure ChargeControl (A : Mat (Fock Z)) (β γ C t : ℝ) (K : ℕ) : Prop where
  adj : A.IsHermitian
  keep : ∀ m, Commute A (sectionAt Z m m)
  band : ∀ {m}, D.first ≤ m → m ≤ D.last → 1 ≤ massOf (sectionAt Z m m) A
  floor : (β*(γ/2)) • D.faults ≤ -A + (Fintype.card T * (β*toll γ C t)) • (1:Mat (Fock Z))
  shift : ∀ a (i j : D.Spin a), let R := D.unit a i j
    Guard (Rᴴ * (A*R-R*A)) (D.bill a β γ C t)
  size : ∀ a, Fintype.card (D.piece a).X ≤ K
  temp : 0 < β
  gap : 0 < γ

namespace ChargeControl
variable {D} (q : D.ChargeControl A β γ C t K)
include q

omit [DecidableEq T] in
theorem density (hl : D.first ≤ m) (hu : m ≤ D.last) :
    (β*(γ/2)) * D.bad m A ≤
      (Fintype.card T * amount K β γ C t) * massOf (sectionAt Z m m) A := by
  have ht := energy_mean q.adj (section_cut Z m m) (q.keep m) (q.band hl hu)
    (D.state_count q.size) q.floor
  rw [map_smul,smul_eq_mul,← mul_add] at ht
  exact ht

omit [DecidableEq T] in
theorem cap (m : ℕ) :
    massOf (sectionAt Z m m) A ≤ Real.exp (Fintype.card T * amount K β γ C t) := by
  rw [amount,mul_add]
  refine trace_budget q.adj (section_cut Z m m) (D.state_count q.size) ?_
  have ht := q.floor
  rw [neg_add_eq_sub] at ht
  exact sub_nonneg.mp ((smul_nonneg (mul_nonneg q.temp.le (half_pos q.gap).le) D.faults_ge).trans ht)

theorem single (y : ℝ) (m k : ℕ) (a : T) :
    (1+y)*mean A (sectionAt Z m m) (D.movable m k a) ≤
      (K+1:ℝ)*(Real.exp y*massOf (sectionAt Z k k) A + mean A (sectionAt Z m m) (D.bill a β γ C t)) := by
  have ha := q.adj
  have hp := section_cut Z m m
  have hh (j : D.Spin a) (hj : j ∈ D.ready m k a) :
      (1+y)*mean A (sectionAt Z m m) (D.unit a j j) ≤
        Real.exp y*massOf (sectionAt Z k k) A + mean A (sectionAt Z m m) (D.bill a β γ C t) := by
    obtain ⟨i,hi⟩ := (mem_filter.mp hj).2
    have hx := shift_guard ha hp (section_cut Z k k) (q.keep m)
      (D.one_norm a i j) (D.reach_full i j hi)
      (q.shift a i j) y
    rw [D.unit_star,D.unit_times,ite_eq_left rfl] at hx
    exact hx
  rw [movable,map_sum,Finset.mul_sum]
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast D.ready_card (q.size a) m k)
    (add_nonneg (mul_nonneg (Real.exp_pos _).le (mass_ge (section_cut ..) ha))
      (mean_ge ha hp (D.bill_ge a q.temp.le q.gap C t)))

theorem multiple (hl : D.first ≤ m) (hu : m ≤ D.last) (y : ℝ) (k : ℕ) :
    (1+y) * D.room m k A ≤ (K+1:ℝ) *
      (Fintype.card T * (Real.exp y * massOf (sectionAt Z k k) A +
        2 * amount K β γ C t * massOf (sectionAt Z m m) A)) := by
  rw [room,movableSum,map_sum,Finset.mul_sum]
  refine (sum_le_sum (s:=univ) fun a _ =>
    q.single y m k a).trans ?_
  rw [← Finset.mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,D.bill_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hc := q.density hl hu
  have hp : 0 ≤ massOf (sectionAt Z m m) A := zero_le_one.trans (q.band hl hu)
  have hh : β*toll γ C t ≤ amount K β γ C t := le_add_of_nonneg_left (by positivity)
  have hs := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh hp)
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card T))
  change β*(γ/2) * D.bad m A ≤ _ at hc
  change _ + (β*(γ/2) * D.bad m A + (Fintype.card T:ℝ) * (β*toll γ C t * massOf (sectionAt Z m m) A)) ≤ _
  linarith only [hc,hs]

theorem step [Nonempty T] (hs : 2*((p:ℝ)*K) * amount K β γ C t ≤ β*(γ/2))
    (hl : D.first ≤ m) (hu : m ≤ D.last)
    (hm : ∀ M : Mat (Fock Z), M.IsHermitian →
      Fintype.card T * massOf (sectionAt Z m m) M ≤
        ((p:ℝ)*K)*(D.room m k M + D.bad m M)) :
    massOf (sectionAt Z m m) A ≤ Real.exp (moveCost p K (amount K β γ C t)) * massOf (sectionAt Z k k) A := by
  have ha := q.adj
  have hp : 0 ≤ massOf (sectionAt Z m m) A := mass_ge (section_cut ..) ha
  have hv : 0 ≤ massOf (sectionAt Z k k) A := mass_ge (section_cut ..) ha
  have hz := amount_ge K q.temp.le q.gap C t
  have hh := usable (mul_pos q.temp (half_pos q.gap)) (by positivity : 0 ≤ (p:ℝ)*K)
    (hm A ha) (q.density hl hu) hs
    (mul_nonneg (Nat.cast_nonneg _) hp)
  unfold moveCost
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) p)) (by positivity))) hv)
  exact absorb (by positivity : 0 < (Fintype.card T:ℝ)) (by positivity)
    (by positivity : (0:ℝ) ≤ K+1) hh (q.multiple hl hu _ k) hz hv

theorem ratio [Nonempty T] (hs : 2*((p:ℝ)*K) * amount K β γ C t ≤ β*(γ/2))
    (hm : D.margin m p) (n : ℕ) :
    massOf (sectionAt Z n n) A ≤
      Real.exp (moveCost p K (amount K β γ C t) * |(n:ℝ)-m|) * massOf (sectionAt Z m m) A := by
  obtain ⟨hl,hu⟩ := D.margin_in hm
  let f := fun n => massOf (sectionAt Z n n) A
  by_cases hn : D.first ≤ n ∧ n ≤ D.last
  · refine inside_walk (f:=f) hl hu ?_ ?_ hn
    · intro j hj h₁
      exact q.step hs (by omega) h₁ (D.lower_ready q.size hm hj)
    intro j hj h₁
    exact q.step hs h₁ (by omega) (D.raise_ready q.size hm hj)
  have hy := amount_ge K q.temp.le q.gap C t
  exact far_walk (f:=f) hy (moveCost_le p K hy) hm.1 hm.2 (q.band hl hu)
    (q.cap n) hn

end ChargeControl
end Layout

end Embed

end Exciton
