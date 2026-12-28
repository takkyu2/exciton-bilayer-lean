module

public import Exciton.FocusPath

/-! Canonical two-time and equal-time estimates for arbitrary operator-norm contractions, independent of the total number of links. -/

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
variable {J : Finset ι} {g' : Net Z R}


def focusSlope (p K d : ℕ) (γ b x : ℝ) :=
  81 * focusCost p K d γ b x / focusRadius d γ b

theorem focusSlope_pos (p K d : ℕ) (hg : 0 < γ) (hb : 0 ≤ b) (x : ℝ) :
    0 < focusSlope p K d γ b x :=
  div_pos (mul_pos (by norm_num) (focusCost_pos ..)) (focus_room d hg hb).1

omit [Fintype T] [DecidableEq T] in
theorem twin_equal (hM : Commute M (sectionAt Z m m)) (N : Mat (Fock Z)) (u : ℝ) :
    twins M M (sectionAt Z m m) 1 N u = (exp M * sectionAt Z m m * N).trace := by
  have he : (1-u) • M + u • M = M := by rw [← add_smul,sub_add_cancel,one_smul]
  rw [twins,Matrix.mul_one,Matrix.mul_assoc _ (sectionAt Z m m),
    ← Matrix.mul_assoc (sectionAt Z m m),((hM.smul_left u).exp_left).symm.eq,
    Matrix.mul_assoc (exp (u • M)) (sectionAt Z m m) (sectionAt Z m m), (section_cut Z m m).square,
    ← Matrix.mul_assoc,← Matrix.exp_add_of_commute _ _
      (((Commute.refl M).smul_left _).smul_right _),he]

namespace Budget
variable {D}
variable (q : D.Budget G α g m p K d γ b β t)
include q

theorem exchange_patch [Nonempty T] (hr : Routed D.label G g' α) (hw : Bound α g' b)
    (he : ∀ i ∉ J, bundle α g' θ i = bundle α g 0 i)
    (hj : J.card ≤ 2*d) (ht : |t| ≤ focusRadius d γ b) (hn : t ≠ 0)
    (hk : 0 < k) (hM : ‖M‖ ≤ 1) (hN : ‖N‖ ≤ 1) :
    let P := sectionAt Z m m
    ‖twins (D.thermal (bundle α g 0) β t) (D.thermal (bundle α g' θ) β t)
        P M N (dt (k+k)) -
      twins (D.blend G (bundle α g 0) J β t) (D.blend G (bundle α g' θ) J β t)
        P M N (dt (k+k))‖ ≤
      focusSlope p K d γ b (β*t^2) * |t| * D.packet α g 0 m β t := by
  exact (twin_change rfl hk (section_cut ..) hM hN (focus_room d q.gap.1 q.cap).1 ht
    (q.exchange_path (θ:=0) q.route q.bound (fun _ _ => rfl) hj ht hn)
    (q.exchange_path hr hw he hj ht hn)).trans_eq (by unfold focusSlope; ring)

theorem equal_patch [Nonempty T] (hj : J.card ≤ 2*d)
    (ht : |t| ≤ focusRadius d γ b) (hn : t ≠ 0) (hN : ‖N‖ ≤ 1) :
    let P := sectionAt Z m m
    ‖(exp (D.thermal (bundle α g 0) β t) * P * N).trace -
        (exp (D.blend G (bundle α g 0) J β t) * P * N).trace‖ ≤
      focusSlope p K d γ b (β*t^2) * |t| * D.packet α g 0 m β t := by
  have he := q.exchange_patch (θ:=0) q.route q.bound (fun _ _ => rfl) hj ht hn
    (k:=1) one_pos (M:=1) (by simp) hN
  simpa only [twin_equal (D.thermal_keep α g 0 β t m),
    twin_equal (D.blend_keep G (keep_bundle m α g 0) J β t)] using he

end Budget
end Layout

end Embed

end Exciton
