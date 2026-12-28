module

public import Exciton.FrozenArray

/-! A uniform lower bound on the exterior partition in terms of the original canonical partition. -/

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

def release (p K d : ℕ) (γ b x : ℝ) (n : ℕ) :=
  9 * (Real.exp (ceiling p K d γ b*(1+x)))^n

theorem release_pos (p K d : ℕ) (γ b x : ℝ) (n : ℕ) : 0 < release p K d γ b x n := by
  unfold release
  positivity

namespace Budget
variable {D}
variable (q : D.Budget G α g m p K d γ b β t)
include q

omit [Fintype Z] [DecidableEq Z] in
theorem silenced (J : Finset ι) : D.Budget G α (dial g (silence α J)) m p K d γ b β t := by
  refine ⟨dial_route q.route _,q.degree,q.cap,?_,q.gap,q.size,q.temp,q.small,q.cold,q.inside⟩
  intro i
  refine le_trans ?_ (q.bound i)
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun r _ => ?_) (by norm_num)
  simp only [dial,silence]
  split <;> simp

theorem restore [Nonempty T] (s : Finset T) :
    D.packet α g 0 m β t ≤ release p K d γ b (β*t^2) s.card *
      D.packet α (dial g (silence α (incident G s))) 0 m β t := by
  let f := dial g (silence α (incident G s))
  have hf := q.silenced (incident G s)
  have hb : 0 ≤ 3*b := by linarith [q.cap]
  have hw : Bound α f (3*b) := fun i => (hf.bound i).trans (by linarith [q.cap])
  have hv : Bound α g (3*b) := fun i => (q.bound i).trans (by linarith [q.cap])
  have hx (i) (hi : i ∉ incident G s) : bundle α g 0 i = bundle α f 0 i := by
    unfold f
    rw [← mute_eq]
    simp [mute,hi]
  have hh := D.patch_canonical hf.route q.degree hb hw q.gap q.size q.temp q.small q.cold
    q.inside hb (bundle_norm hv 0) (fun _ _ ha => D.hop_free q.route ha 0)
    (count_window q.gap.1 hb q.small q.cold).1 hx (keep_bundle m α g 0) Exciton.Bound.one
  rw [Matrix.mul_one] at hh
  have hp : 0 ≤ D.packet α f 0 m β t := mass_ge (section_cut ..)
    (D.thermal_adj (bundle_adj α f 0) _ _)
  let ν := fare p K d β γ (3*b) t + 1
  let C := strength γ (3*b) d
  have hv' : 0 < factor K ν β γ C t := by unfold factor; positivity
  have ht : factor K ν β γ C t ≤ Real.exp (ceiling p K d γ b*(1+β*t^2)) := by
    have he' := Real.exp_le_exp.mpr (spot_le p K d γ b q.temp.le t)
    rw [spotCost,Real.exp_log (mul_pos (by norm_num : (0:ℝ)<9) hv')] at he'
    exact (le_mul_of_one_le_left hv'.le (by norm_num : (1:ℝ)≤9)).trans he'
  exact (Complex.re_le_norm _).trans (hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv'.le ht s.card) (by norm_num)) hp))

end Budget
end Layout

end Embed

end Exciton
