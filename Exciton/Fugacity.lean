module

public import Exciton.Ratio

/-! Generating functions and zero charge coefficients of actual Fock matrices. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Orbital Weak

variable {X E : Type} [Fintype X] [DecidableEq X] {d : Pairing X}
    {g : Net X E} {Ω : Finset E} {x y : X} {u : Mode X} {p : Bool}
    {K : Op (Mode X)} {z : Source} {β U : ℝ} {A B : E → ℝ} {w : ℂ} {l : E → ℂ}

variable {J : Type} [Fintype J]

def series (q : J → Q) (p : J → ℂ) (z : Source) :=
  ∑ i, Complex.exp (couple z (q i)) * p i

def selected (q : J → Q) (p : J → ℂ) := ∑ i with q i = 0, p i

def CoefficientBound (q : J → Q) (p : J → ℂ) (β C : ℝ) :=
  ∀ (r : J → ℂ) (B : ℝ), 0 ≤ B →
    (∀ z, Strip β z → ‖series q r z‖ ≤ ‖series q p z‖ * B) →
    ‖selected q r‖ ≤ ‖selected q p‖ * (C * B)

abbrev weights (K : Op (Mode X)) (β : ℝ) := (exp (β • K)).diag

theorem series_zero (q : J → Q) (p : J → ℂ) : series q p 0 = ∑ i, p i := by
  simp [series]

theorem exp_entries [DecidableEq J] (f : J → ℂ) :
    exp (diagonal f) = diagonal (fun i => Complex.exp (f i)) := by
  rw [Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Complex.exp_eq_exp_ℂ]
  exact map_exp (Pi.evalRingHom (fun _ : J => ℂ) i) (continuous_apply i) f

theorem shift_heat (hm : Moves d K 0) (hb : β ≠ 0) (z : Source) :
    exp (β • shifted d K β z) = exp (source d z) * exp (β • K) := by
  rw [shifted,smul_add,smul_smul,mul_inv_cancel₀ hb,one_smul,add_comm,
    Matrix.exp_add_of_commute _ _ ((source_comm hm z).symm.smul_right β)]

theorem series_trace (d : Pairing X) (M : Op (Mode X)) (z : Source) :
    series (qsum d) M.diag z = (exp (source d z) * M).trace := by
  simp [series,source,exp_entries,Matrix.trace,diagonal_mul]

theorem series_partition (hm : Moves d K 0) (hb : β ≠ 0) (z : Source) :
    series (qsum d) (weights K β) z = partition (shifted d K β z) β := by
  rw [weights,series_trace,partition,shift_heat hm hb]

theorem series_insert (hm : Moves d K 0) (hb : β ≠ 0) (z : Source) (M : Op (Mode X)) :
    series (qsum d) (exp (β • K) * M).diag z = (exp (β • shifted d K β z) * M).trace := by
  rw [series_trace,shift_heat hm hb,Matrix.mul_assoc]

theorem selected_trace (d : Pairing X) (M : Op (Mode X)) :
    selected (qsum d) M.diag = traceAt d 0 M :=
  (traceAt_eq d 0 M).symm

theorem transfer {C B : ℝ} (hm : Moves d K 0) (hb : β ≠ 0)
    (hp : CoefficientBound (qsum d) (weights K β) β C) (M : Op (Mode X)) (hB : 0 ≤ B)
    (hc : ∀ z, Strip β z →
      ‖(exp (β • shifted d K β z) * M).trace‖ ≤ ‖partition (shifted d K β z) β‖ * B) :
    ‖traceAt d 0 (exp (β • K) * M)‖ ≤ ‖traceAt d 0 (exp (β • K))‖ * (C * B) := by
  rw [← selected_trace,← selected_trace]
  apply hp _ B hB
  intro z hz
  rw [series_insert hm hb,series_partition hm hb]
  exact hc z hz

end Exciton.Cold
