module

public import Exciton.SoftUpper

/-! Only incident links enter the norm of a local commutator. -/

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

omit [Fintype T] [Fintype ι] [DecidableEq ι] in
theorem second_norm (G : Links T ι) (hg : D.uniform γ) (hv : ‖V i‖ ≤ b) :
    ‖D.second G V i‖ ≤ b^2/γ := by
  have hn {M N : Mat (Fock Z)} {x y : ℝ} (h : ‖M‖ ≤ x) (k : ‖N‖ ≤ y) :
      ‖M*N‖ ≤ x*y :=
    (norm_mul_le M N).trans (mul_le_mul h k (norm_nonneg _) ((norm_nonneg _).trans h))
  have hp := (D.joint G hg i).cut.norm_le
  rw [second,norm_neg]
  exact (hn (hn (hn (hn hp hv) (D.joint G hg i).inverse_norm) hv) hp).trans_eq (by ring)

def loadAt (x b γ : ℝ) (d : ℕ) := 2 * (|x| * (d * (b^2/γ)))

omit [Fintype T] [DecidableEq ι] in
theorem incident_norm (hg : D.uniform γ) (hd : G.Degree d) (hv : ∀ i, ‖V i‖ ≤ b)
    (x : ℝ) (a : T) : ‖D.localGain G V x a‖ ≤ |x| * (d * (b^2/γ)) := by
  rw [localGain,gain,norm_smul,norm_neg,Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans ((sum_le_sum fun i _ =>
    D.second_norm G hg (hv i)).trans ?_)) (abs_nonneg _)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd a)) (div_nonneg (sq_nonneg _) hg.1.le)

theorem comm_gain (h : Routed D.label G g α) (hg : D.uniform γ) (hd : G.Degree d)
    (hw : Bound α g b) (θ : R → ℝ) (x : ℝ) (a : T)
    (J : Mat (Fock (D.piece a).X)) (hn : ‖ship (D.piece a).injective J‖ ≤ 1) :
    ‖bracket (D.gain G (bundle α g θ) x univ) (ship (D.piece a).injective J)‖ ≤
      loadAt x b γ d := by
  have hs : Commute (ship (D.piece a).injective J)
      (D.gain G (bundle α g θ) x (univ \ G.starAt a)) := by
    refine (Commute.sum_right _ _ _ fun i hi => D.remote_second h ?_ J θ).smul_right _
    exact fun he => (mem_sdiff.mp hi).2 (G.in_star.mpr he)
  have he : D.gain G (bundle α g θ) x univ = D.gain G (bundle α g θ) x (univ \ G.starAt a) +
      D.localGain G (bundle α g θ) x a := by
    rw [localGain,gain,gain,gain,← smul_add,sum_sdiff (subset_univ _)]
  rw [he]
  change ‖(D.gain G (bundle α g θ) x (univ \ G.starAt a) + D.localGain G (bundle α g θ) x a) * (ship (D.piece a).injective J) - (ship (D.piece a).injective J) * (D.gain G (bundle α g θ) x (univ \ G.starAt a) + D.localGain G (bundle α g θ) x a)‖ ≤ _
  rw [Matrix.add_mul,Matrix.mul_add,hs.eq,add_sub_add_left_eq_sub]
  refine (norm_bracket _ _).trans ((mul_le_of_le_one_right (by positivity) hn).trans ?_)
  exact mul_le_mul_of_nonneg_left (D.incident_norm hg hd (bundle_norm hw θ) x a)
    (by norm_num)

end Layout

end Embed

end Exciton
