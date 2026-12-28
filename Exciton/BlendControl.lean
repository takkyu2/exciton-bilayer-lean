module

public import Exciton.BlendToll
public import Exciton.ChargeWall

/-! The same canonical transfer cost for any subset of exchanged contacts. -/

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

open Ribbon
variable {J F I B : Finset ι} {g' : Net Z R}

variable {f : ℝ → ℝ → ℝ}

omit [Fintype T] [DecidableEq ι] [Fintype ι] in
theorem gain_by_card (G : Links T ι) (hg : D.uniform γ) (hv : ∀ i, ‖V i‖ ≤ b)
    (hj : J.card ≤ n*d) (hx : 0 ≤ x) :
    ‖D.gain G V x J‖ ≤ n * loadAt x b γ d := by
  rw [gain,norm_smul,Real.norm_eq_abs,abs_neg,loadAt,abs_of_nonneg hx]
  have h₀ := hg.1
  refine (mul_le_mul_of_nonneg_left
    (local_sum_le (fun i => D.second_norm G hg (hv i)) (by positivity) hj) hx).trans ?_
  rw [Nat.cast_mul]
  nlinarith only [show 0 ≤ ↑n * x * ↑d * (b^2/γ) by positivity]

namespace Budget
variable {D}
variable (q : D.Budget G α g m p K d γ b β t)
include q

theorem blend_control (θ : R → ℝ) (J : Finset ι) :
    D.ChargeControl (D.blend G (bundle α g θ) J β t) β γ (strength γ (3*b) d) t K := by
  have hs := (count_window q.gap.1 (mul_nonneg (by norm_num) q.cap) q.small q.cold).1
  obtain ⟨hh,hc⟩ := reserve_cost q.gap.1 q.cap hs q.temp.le
  have hr := dial_route q.route (silence α J)
  have hw := cut_bound q.bound J
  have hβ := q.temp
  have hz := mul_nonneg hβ.le (sq_nonneg t)
  refine ⟨D.blend_self G (bundle_adj α g θ) J β t,fun n =>
    D.blend_keep G (keep_bundle n α g θ) J β t,?_,?_,?_,q.size,q.temp,q.gap.1⟩
  · intro k hl hu
    refine (D.packet_one hr θ hl hu β t).trans (mass_le (section_cut ..)
      (D.thermal_adj (bundle_adj _ _ _) _ _) (D.thermal_keep _ _ _ _ _ _)
      (D.blend_keep G (keep_bundle _ _ _ _) _ _ _) (compress_le (section_cut ..) ?_))
    rw [blend,mute_eq]
    exact le_add_of_nonneg_right (D.gain_pos G (bundle_adj _ _ _) hz J)
  · have hn := D.gain_by_card G q.gap (bundle_norm q.bound θ)
      ((card_le_univ J).trans (link_count q.degree)) hz
    have hu := Growth.norm hn
    rw [Growth,symm_self (D.gain_adj G (bundle_adj α g θ) _ _)] at hu
    refine (D.exponent_floor hr θ q.degree q.cap hw q.gap hh q.temp.le).trans ?_
    rw [blend,mute_eq,neg_add,add_assoc]
    apply add_le_add le_rfl
    rw [le_neg_add_iff_add_le,add_comm]
    refine (add_le_add le_rfl hu).trans ?_
    rw [← add_smul,← mul_add]
    exact smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)) zero_le_one
  intro a i j
  have hd := (D.tangent_guard hr θ q.degree q.cap hw hh q.temp.le a i j).add
    (D.sparse_bracket q.route q.gap q.degree q.bound θ (β*t^2) J a i j)
  dsimp only
  rw [blend,mute_eq,Matrix.add_mul,Matrix.mul_add,add_sub_add_comm,Matrix.mul_add]
  apply hd.expand
  rw [bill,add_assoc,← add_smul]
  exact add_le_add le_rfl (smul_le_smul_of_nonneg_right hc zero_le_one)

theorem blend_wall [Nonempty T] (hc : D.concord G g α J) :
    (exp (D.blend G (bundle α g 0) J β t + barrier Z m p K d β t γ b)).trace.re ≤
      9 * massOf (sectionAt Z m m) (D.blend G (bundle α g 0) J β t) := by
  have hp := (D.blend_channel q.route hc q.temp.le t).heat zero_le_one
  rw [one_smul] at hp
  exact (q.blend_control 0 J).wall hp
    (count_window q.gap.1 (mul_nonneg (by norm_num) q.cap) q.small q.cold).2
    (D.blend_source q.route.proper G α J β t) q.inside

end Budget
end Layout

end Embed

end Exciton
