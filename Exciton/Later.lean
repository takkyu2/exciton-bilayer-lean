module

public import Exciton.Silent

/-! Records of occupation measurements in the interaction representation. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Winding

open Filter Topology
open scoped ContDiff ComplexOrder ComplexConjugate Kronecker
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {K D M N : ℝ → Mat I} {P : J → Mat I} {s t U β : ℝ}
variable {a : ℝ} {W : ℝ → Mat I}

inductive Record (K : ℝ → Mat I) (P : J → Mat I) (β : ℝ) :
    ℝ → (ℝ → Mat I) → Prop where
  | done {a : ℝ} (ha : a < β) : Record K P β a (fun _ => 1)
  | more {a t : ℝ} {W : ℝ → Mat I} (ha : a < t) (j : J) (hw : Record K P β t W) :
      Record K P β a (fun s => W s * pick K (P j) t s)

omit [Fintype J] in
theorem Record.before (h : Record K P β a W) : a < β := by
  induction h with
  | done ha => exact ha
  | more h _ _ ih => exact h.trans ih

omit [Fintype J] in
theorem Record.delay (h : Record K P β a W) : ∃ b, a < b ∧ ∀ t < b, Record K P β t W := by
  cases h with
  | done ha => exact ⟨β,ha,fun _ ht => .done ht⟩
  | more h j hw => exact ⟨_,h,fun _ ht => .more ht j hw⟩

omit [Fintype J] in
theorem Record.smooth (h : Record K P β a W) (hk : ContDiff ℝ ∞ K) : ContDiff ℝ ∞ W := by
  induction h with
  | done => exact contDiff_const
  | @more _ t _ _ j _ ih => exact ih.mul ((slide_joint hk (P j)).left t)

def signal (K : ℝ → Mat I) (β : ℝ) (W D : ℝ → Mat I) := fun s : ℝ =>
  (exp (β • K s) * (W s * D s)).trace

theorem signal_eq (K : ℝ → Mat I) (β : ℝ) (W D : ℝ → Mat I) :
    signal K β W D = fun s => (exp (β • K s) * (W s * D s)).trace := rfl

theorem signal_smooth (hk : ContDiff ℝ ∞ K) (hw : ContDiff ℝ ∞ W)
    (hd : ContDiff ℝ ∞ D) (β : ℝ) : ContDiff ℝ ∞ (signal K β W D) :=
  (traceLinearMap I ℝ ℂ).toContinuousLinearMap.contDiff.comp
    ((thermal (hk.const_smul β)).mul (hw.mul hd))

theorem Record.zero [Nonempty I] (hk : ContDiff ℝ ∞ K) (hd : ContDiff ℝ ∞ D)
    (hu : 0 < U) (h : Record K P β a W) (he : energy K P U β D a = 0) :
    deriv (signal K β W D) 0 = 0 := by
  induction h generalizing D with
  | done ha => simpa [signal_eq] using end_deriv hk hd hu ha.le he
  | @more a t W ha j hw ih =>
    simpa only [signal_eq,touch,Matrix.mul_assoc] using
      ih (touch_smooth hk hd t (P j)) (propagate_density hk hd hu hw.before ha he j)

structure Null (K : ℝ → Mat I) (P : J → Mat I) (β : ℝ) (D : ℝ → Mat I) : Prop where
  smooth : ContDiff ℝ ∞ D
  zero : ∀ W, Record K P β 0 W → deriv (signal K β W D) 0 = 0

def Retains (K : ℝ → Mat I) (P : J → Mat I) (β : ℝ) (M : ℝ → Mat I) :=
  ∀ D, Null K P β D → Null K P β (fun s => M s * D s)

theorem Null.initial [Nonempty I] (hk : ContDiff ℝ ∞ K) (hu : 0 < U)
    (he : energy K P U β (fun _ => 1) 0 = 0) :
    Null K P β (fun _ => 1) :=
  ⟨contDiff_const,fun _ h => h.zero hk contDiff_const hu he⟩

end Winding

end Exciton
