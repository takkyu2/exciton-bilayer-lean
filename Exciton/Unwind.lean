module

public import Exciton.Anchor
public import Exciton.CellCuts

/-! Switching on the entire perturbation at once, including the repulsion, leaves the angular mean zero. -/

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
variable {R : Op (Mode X)} {s : ℝ}

theorem Mild.factor (h : Mild R) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Mild (s • R) := by
  intro A u b
  rw [← Complex.coe_smul,map_smul]
  apply ((h A u b).smul _).mono
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1]
  exact mul_le_of_le_one_left (by norm_num) hs.2

theorem weights_continuous (R : Op (Mode X)) (d : Pairing X) (β : ℝ) (i : Space X) :
    Continuous fun s : ℝ => weights (freeGen d + s • R) β i := by
  simp only [weights,diag_apply]
  fun_prop

theorem Mild.center (h : Mild R) (hm : Moves d R 0) (hb : 2000 ≤ β)
    {y : ℂ} (hy : |y.re| ≤ 99*β/100) (b : Bool) :
    cyl (fun x => mean (qsum d) (weights (freeGen d + R) β) b (axes b x y)) 0 0 = 0 := by
  rw [← contour_zero]
  have he := contour_invariant (q := qsum d) (b := b) (y := y)
    (fun s : ℝ => weights (freeGen d + s • R) β) (weights_continuous R d β)
    (fun s hs t => by
      have hk : Moves d (freeGen d + s • R) 0 := (Moves.diag _).add (hm.real s)
      rw [series_partition hk (by linarith)]
      exact ((h.factor hs).bound hb (strip_line (by linarith) hy b t) d).1)
  rw [zero_smul,add_zero,one_smul,anchor d (by linarith) hy b] at he
  exact he.symm

theorem no_winding (hs : Small g Ω U) (hb : 2000 ≤ β)
    {y : ℂ} (hy : |y.re| ≤ 99*β/100) (d : Pairing X) (b : Bool) :
    cyl (fun x => mean (qsum d) (weights (model d g Ω U 0 0 0 1) β) b (axes b x y)) 0 0 = 0 :=
  (hs.mild (within_zero _) d).center (drive_moves d g Ω U 0 0 0 1) hb hy b

end Exciton.Cold
