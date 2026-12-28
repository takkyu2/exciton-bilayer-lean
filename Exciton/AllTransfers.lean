module

public import Exciton.RoomMean
public import Exciton.TangentSum

/-! Sum the physical energy and entropy costs over the eligible local transitions. -/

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

theorem amount_ge (K : ℕ) (he : 0 ≤ β) (hg : 0 < γ) (C t : ℝ) :
    0 ≤ amount K β γ C t := by unfold amount toll; positivity

omit [DecidableEq T] in
theorem bill_sum (M : Mat (Fock Z)) (m : ℕ) (β γ C t : ℝ) :
    ∑ a, mean M (sectionAt Z m m) (D.bill a β γ C t) =
      β*(γ/2) * D.bad m M + Fintype.card T * (β*toll γ C t*massOf (sectionAt Z m m) M) := by
  rw [← map_sum,bad,faults]
  simp only [bill,sum_add_distrib,← Finset.smul_sum,map_add,map_smul,smul_eq_mul]
  rw [sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,map_smul,smul_eq_mul,
    mean_one M (section_cut ..),mul_left_comm]

theorem transfers (hr : Routed D.label G g α) (θ : R → ℝ)
    (hd : G.Degree d) (hb : 0 ≤ b) (hw : Bound α g b) (hg : D.uniform γ)
    (h : Small γ b C t d) (he : 0 ≤ β) (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hl : D.first ≤ m) (hu : m ≤ D.last) (y : ℝ) (k : ℕ) :
    let A := D.thermal (bundle α g θ) β t
    (1+y) * D.room m k A ≤ (K+1:ℝ) *
      (Fintype.card T * (Real.exp y * D.packet α g θ k β t +
        2 * amount K β γ C t * D.packet α g θ m β t)) := by
  intro A
  rw [room,movableSum,map_sum,Finset.mul_sum]
  refine (sum_le_sum (s:=univ) fun a _ =>
    D.one_transfer hr θ hd hb hw hg h he hK y m k a).trans ?_
  rw [← Finset.mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,D.bill_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hc := D.fault_density hr θ hd hb hw hg h he hK hl hu
  have hp : 0 ≤ D.packet α g θ m β t := zero_le_one.trans (D.packet_one hr θ hl hu β t)
  have hh : β*toll γ C t ≤ amount K β γ C t := le_add_of_nonneg_left (by positivity)
  have hs := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh hp)
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card T))
  change β*(γ/2) * D.bad m A ≤ _ at hc
  change _ + (β*(γ/2) * D.bad m A + (Fintype.card T:ℝ) * (β*toll γ C t * D.packet α g θ m β t)) ≤ _
  linarith only [hc,hs]

end Layout

end Embed

end Exciton
