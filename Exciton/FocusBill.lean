module

public import Exciton.FocusRoom

/-! Cost for the exterior and the source, with the original microscopic partition function as denominator. -/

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


def focusCost (p K d : ℕ) (γ b x : ℝ) :=
  Real.exp (x*focusShift d γ b) * Real.exp (ceiling p K d γ b*(1+x))^(4*d) * 9

theorem focusCost_pos (p K d : ℕ) (γ b x : ℝ) : 0 < focusCost p K d γ b x := by
  unfold focusCost
  positivity

def barrier (Z : Type) [Fintype Z] [DecidableEq Z] (m p K d : ℕ) (β t γ b : ℝ) :=
  Thermal.source Z (taxBoth m (fare p K d β γ (3*b) t + 1) 0)

namespace Budget
variable {D}
variable (q : D.Budget G α g m p K d γ b β t)
include q

theorem flexible_bill [Nonempty T] (hs : s.card ≤ n)
    (hv : ∀ i, ‖V i‖ ≤ b) (hz : ∀ a i, a ∈ G.ends i → D.P a * V i * D.P a = 0)
    (he : ∀ i ∉ incident G s, V i = bundle α g 0 i)
    (hm : M.IsHermitian)
    (hle : M ≤ symmPart (D.thermal V β t) + barrier Z m p K d β t γ b +
      (β*(γ/2)) • D.faultsAt s + w • (1:Mat (Fock Z))) :
    (exp M).trace.re ≤ Real.exp w * Real.exp (ceiling p K d γ b*(1+β*t^2))^n * 9 * D.packet α g 0 m β t := by
  let ν := fare p K d β γ (3*b) t + 1
  let C := strength γ (3*b) d
  let f := taxBoth m ν 0
  have hb : 0 ≤ 3*b := mul_nonneg (by norm_num) q.cap
  have hn : 0 ≤ ν := add_nonneg (fare_ge _ _ _ q.temp.le q.gap.1 _ _) zero_le_one
  have hf : BoundedShift f ν := by simpa [f] using taxBoth_shift m hn 0
  have hw := (count_window q.gap.1 hb q.small q.cold).1
  have hx : (symmPart (D.thermal V β t) + barrier Z m p K d β t γ b +
      (β*(γ/2)) • D.faultsAt s).IsHermitian :=
    ((show (symmPart _).IsHermitian by simp [IsHermitian,symmPart,add_comm]).add
      (source_adj Z f)).add ((D.faultsAt_ge s).posSemidef.isHermitian.smul
        (by simp [IsSelfAdjoint]))
  have hh := D.patch_thermal q.route 0 q.degree hb (fun i => (hv i).trans (by linarith [q.cap]))
    hz q.gap hw q.temp.le q.size hn hf he hx le_rfl
  have hp : 0 < factor K ν β γ C t := by unfold factor; positivity
  have hβ := q.temp
  have ha := D.soft_cap q.route q.degree hb (fun i => (q.bound i).trans (by linarith [q.cap]))
    q.gap q.size q.temp q.small q.cold q.inside
  have hf' : factor K ν β γ C t ≤ Real.exp (ceiling p K d γ b*(1+β*t^2)) := by
    have he' := Real.exp_le_exp.mpr (spot_le p K d γ b hβ.le t)
    rw [spotCost,Real.exp_log (mul_pos (by norm_num : (0:ℝ)<9) hp)] at he'
    exact (le_mul_of_one_le_left hp.le (by norm_num : (1:ℝ)≤9)).trans he'
  have hp' := pow_le_pow_left₀ hp.le hf' s.card
  have hc := hp'.trans (pow_le_pow_right₀ (Real.one_le_exp_iff.mpr
    (mul_nonneg (ceiling_pos ..).le (by positivity))) hs)
  have hZ : 0 ≤ D.packet α g 0 m β t := mass_ge (section_cut ..) (D.thermal_adj (bundle_adj α g 0) _ _)
  refine (trace_upper hm hle).trans ((mul_le_mul_of_nonneg_left (hh.trans
    ((mul_le_mul_of_nonneg_left ha (pow_nonneg hp.le _)).trans
      (mul_le_mul_of_nonneg_right hc (mul_nonneg (by norm_num) hZ)))) (Real.exp_pos _).le).trans_eq ?_)
  ring

theorem local_bill [Nonempty T] (hs : s.card ≤ 4*d)
    (hv : ∀ i, ‖V i‖ ≤ b) (hz : ∀ a i, a ∈ G.ends i → D.P a * V i * D.P a = 0)
    (he : ∀ i ∉ incident G s, V i = bundle α g 0 i)
    (hm : M.IsHermitian)
    (hle : M ≤ symmPart (D.thermal V β t) + barrier Z m p K d β t γ b +
      (β*(γ/2)) • D.faultsAt s + (β*t^2*focusShift d γ b) • (1:Mat (Fock Z))) :
    (exp M).trace.re ≤ focusCost p K d γ b (β*t^2) * D.packet α g 0 m β t := by
  exact q.flexible_bill hs hv hz he hm hle

end Budget
end Layout

end Embed

end Exciton
