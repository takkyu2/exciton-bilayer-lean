module

public import Exciton.FluxSeparation

/-! One algebra of tests for the heat trace and the ground-state gauge. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Winding

open Filter Topology Spread Weak
open scoped ContDiff ComplexOrder ComplexConjugate Kronecker
variable {I J : Type} [Fintype I] [DecidableEq I]
    {K D M N : ℝ → Mat I} {P : J → Mat I} {V : Mat I}

/-- Products of densities and their time velocities in a single species. -/
inductive Test (K : ℝ → Mat I) (P : J → Mat I) : (ℝ → Mat I) → Prop
  | number (x : J) : Test K P (fun _ => P x)
  | motion (x : J) : Test K P (fun s => P x * K s - K s * P x)
  | sub {M N : ℝ → Mat I} : Test K P M → Test K P N → Test K P (fun s => M s - N s)
  | mul {M N : ℝ → Mat I} : Test K P M → Test K P N → Test K P (fun s => M s * N s)
  | scale {M : ℝ → Mat I} (z : ℂ) : Test K P M → Test K P (fun s => z • M s)

theorem Test.insert (h : Test K P M) (hk : ContDiff ℝ ∞ K) (β : ℝ) :
    Retains K P β M := by
  induction h with
  | number x => exact Retains.occupation hk P β x
  | motion x => exact Retains.velocity hk P β x
  | sub _ _ ih jh => exact ih.sub jh hk
  | mul _ _ ih jh => exact ih.mul jh
  | scale z _ ih => exact ih.scale hk z

omit [DecidableEq I] in
theorem Test.adj (h : Test K P M) (hk : ∀ s, (K s).IsHermitian)
    (hp : ∀ x, (P x).IsHermitian) : Test K P (fun s => (M s)ᴴ) := by
  induction h with
  | number x => simp only [(hp x).eq]; exact .number x
  | motion x =>
    have hh : Test K P (fun s => (-1:ℂ) • (P x * K s - K s * P x)) := .scale _ (.motion x)
    simpa only [conjTranspose_sub,conjTranspose_mul,fun s => (hk s).eq,(hp x).eq,
      neg_one_smul,neg_sub] using hh
  | sub _ _ ih jh => simpa only [conjTranspose_sub] using ih.sub jh
  | mul _ _ ih jh => simpa only [conjTranspose_mul] using jh.mul ih
  | scale z _ ih => simpa only [conjTranspose_smul] using Test.scale (star z) ih

def tangentBy (V : Mat I) (M : ℝ → Mat I) :=
  HasDerivAt M (V * M 0 - M 0 * V) (0:ℝ)

omit [DecidableEq I] in
theorem tangentBy.sub (h : tangentBy V M) (k : tangentBy V N) :
    tangentBy V (fun s => M s - N s) := by
  unfold tangentBy at *
  convert h.fun_sub k using 1 <;> try rfl
  rw [Matrix.mul_sub,Matrix.sub_mul]
  abel

theorem tangentBy.mul (h : tangentBy V M) (k : tangentBy V N) :
    tangentBy V (fun s => M s * N s) := by
  unfold tangentBy at *
  convert h.mul k using 1 <;> try rfl
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
  abel

omit [DecidableEq I] in
theorem tangentBy.scale (h : tangentBy V M) (z : ℂ) :
    tangentBy V (fun s => z • M s) := by
  unfold tangentBy at *
  rw [Matrix.mul_smul,Matrix.smul_mul,← smul_sub]
  exact h.const_smul z

theorem Test.tangent (h : Test K P M) (hk : tangentBy V K)
    (hp : ∀ x, P x * V = V * P x) : tangentBy V M := by
  have hn (x : J) : tangentBy V (fun _ => P x) := by
    rw [tangentBy,hp,sub_self]
    exact hasDerivAt_const _ _
  induction h with
  | number x => exact hn x
  | motion x => exact ((hn x).mul hk).sub (hk.mul (hn x))
  | sub _ _ ih jh => exact ih.sub jh
  | mul _ _ ih jh => exact ih.mul jh
  | scale z _ ih => exact ih.scale z


end Winding

end Exciton
