module

public import Exciton.MarginLimit

/-! Canonical comparison relative to the mixed background itself. -/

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

open Expansion Cascade
variable {ρ : ℝ} {Y : Finset ι}

namespace Budget
variable {D}
variable (q : D.Budget G α g m p K d γ b β t)
include q

theorem reserve_bill [Nonempty T] (hy : D.concord G g α Y) (hs : s.card ≤ n)
    (hv : ∀ i, ‖V i‖ ≤ b) (hz : ∀ a i, a ∈ G.ends i → D.P a * V i * D.P a = 0)
    (he : ∀ i ∉ incident G s, V i = mute Y (bundle α g 0) i)
    (hW : W.IsHermitian) (ho : D.Idle s W) (hle' : W ≤ D.gain G (bundle α g 0) (β*t^2) Y)
    (hm : M.IsHermitian)
    (hle : M ≤ symmPart (D.thermal V β t) + barrier Z m p K d β t γ b +
      (β*(γ/2)) • D.faultsAt s + W + w • (1:Mat (Fock Z))) :
    (exp M).trace.re ≤ Real.exp w * Real.exp (ceiling p K d γ b*(1+β*t^2))^n * 9 * massOf (sectionAt Z m m) (D.blend G (bundle α g 0) Y β t) := by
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
  rw [mute_eq] at he
  have hh := D.patch_extra (dial_route q.route (silence α Y)) 0 q.degree hb (fun i => (hv i).trans (by linarith [q.cap]))
    hz q.gap hw q.temp.le q.size hn hf he hW ho hle' (hx.add hW) le_rfl
  have hp : 0 < factor K ν β γ C t := by unfold factor; positivity
  have hβ := q.temp
  have ha := q.blend_wall hy
  nth_rw 1 [blend] at ha
  rw [mute_eq,add_right_comm _ _ (barrier Z m p K d β t γ b)] at ha
  have hf' : factor K ν β γ C t ≤ Real.exp (ceiling p K d γ b*(1+β*t^2)) := by
    have he' := Real.exp_le_exp.mpr (spot_le p K d γ b hβ.le t)
    rw [spotCost,Real.exp_log (mul_pos (by norm_num : (0:ℝ)<9) hp)] at he'
    exact (le_mul_of_one_le_left hp.le (by norm_num : (1:ℝ)≤9)).trans he'
  have hp' := pow_le_pow_left₀ hp.le hf' s.card
  have hc := hp'.trans (pow_le_pow_right₀ (Real.one_le_exp_iff.mpr
    (mul_nonneg (ceiling_pos ..).le (by positivity))) hs)
  have hZ : 0 ≤ massOf (sectionAt Z m m) (D.blend G (bundle α g 0) Y β t) := mass_ge (section_cut ..) (q.blend_control 0 Y |>.adj)
  refine (trace_upper hm hle).trans ((mul_le_mul_of_nonneg_left (hh.trans
    ((mul_le_mul_of_nonneg_left ha (pow_nonneg hp.le _)).trans
      (mul_le_mul_of_nonneg_right hc (mul_nonneg (by norm_num) hZ)))) (Real.exp_pos _).le).trans_eq ?_)
  ring

end Budget
end Layout

end Embed

end Exciton
