module

public import Exciton.Mild

/-! Complex weights for the retained weak hoppings. The repulsion is included without dropping any orbital matrix elements. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Orbital Weak

variable {X E : Type} [Fintype X] [DecidableEq X] {d : Pairing X}
    {g : Net X E} {Ω : Finset E} {x y : X} {u : Mode X} {z : Source} {β h : ℝ}

def pairLine (d : Pairing X) (x y : X) (b : Bool) (t a : ℝ) (w : ℂ) :=
  phase t a w • step d x y b + phase t (-a) w • step d y x b

def edge (d : Pairing X) (g : Net X E) (A B : E → ℝ) (w : ℂ) (e : E) :=
  pairLine d (g.dst e) (g.src e) false (g.amp e) (A e) w +
    pairLine d (g.dst e) (g.src e) true (g.amp e) (-B e) w

def drive (d : Pairing X) (g : Net X E) (Ω : Finset E) (U : ℝ) (A B : E → ℝ)
    (w : ℂ) (y : E → ℂ) :=
  (∑ i ∈ Ω, y i • edge d g A B w i) - U • (∑ x, interaction d x)

theorem pairLine_real (d : Pairing X) (x y : X) (b : Bool) (t a s : ℝ) :
    pairLine d x y b t a s = line d x y b t (s*a) := by
  simp only [pairLine,phase_real,mul_neg,line]

theorem edge_real (d : Pairing X) (g : Net X E) (A B : E → ℝ) (s : ℝ) (e : E) :
    edge d g A B s e = Orbital.link d g (s • A) (s • B) e := by
  simp only [edge,pairLine_real,Orbital.link,Pi.smul_apply,smul_eq_mul,mul_neg]

variable [Fintype E] [DecidableEq E] in
theorem drive_real (d : Matching X) (g : Net X E) (e : X → E) (U : ℝ)
    (A B : E → ℝ) (s : ℝ) :
    drive d.pairs g (weakSet d e) U A B s 1 = perturb g d e U (s • A) (s • B) := by
  simp only [drive,edge_real,Pi.one_apply,one_smul,perturb]

theorem pairLine_moves (d : Pairing X) (x y : X) (b : Bool) (t a : ℝ) (w : ℂ) :
    Moves d (pairLine d x y b t a w) 0 :=
  ((step_moves _ _ _ _).smul _).add ((step_moves _ _ _ _).smul _)

theorem drive_moves (d : Pairing X) (g : Net X E) (Ω : Finset E)
    (U : ℝ) (A B : E → ℝ) (w : ℂ) (y : E → ℂ) :
    Moves d (drive d g Ω U A B w y) 0 := by
  refine Moves.sub (.sum _ (fun _ _ => .smul (.add (pairLine_moves _ _ _ _ _ _ _) (pairLine_moves _ _ _ _ _ _ _)) _)) ?_
  exact (Moves.sum _ fun x _ =>
    (step_moves d x x false).mul0 (Moves.one.sub (step_moves d x x true))).real _

theorem phase_le {a : ℝ} {w : ℂ} (t : ℝ) (ha : |a| ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖phase t a w‖ ≤ 3 * |t| := by
  have he : (a * Complex.I * w).re ≤ 1 := (Complex.re_le_norm ((a * Complex.I) * w)).trans (by
    rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul ha hw (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  rw [phase,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp,mul_comm]
  exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr he).trans
    (by linarith [Real.exp_one_lt_d9])) (abs_nonneg _)

theorem cost_line (K : Op (Mode X)) (d : Pairing X) (x y : X) (b : Bool)
    (t : ℝ) {a : ℝ} {w : ℂ} (ha : |a| ≤ 1) (hw : ‖w‖ ≤ 1) :
    Cost K 0 (pairLine d x y b t a w) (96 * |t|) := by
  refine (((cost_step K d x y b).smul _).add ((cost_step K d y x b).smul _)).mono ?_
  linarith [phase_le t ha hw,phase_le t (show |-a| ≤ 1 by rwa [abs_neg]) hw]

theorem cost_edge (K : Op (Mode X)) (d : Pairing X) (g : Net X E) {A B : E → ℝ}
    {w : ℂ} {i : E} (ha : |A i| ≤ 1) (hb : |B i| ≤ 1) (hw : ‖w‖ ≤ 1) :
    Cost K 0 (edge d g A B w i) (192 * |g.amp i|) := by
  exact ((cost_line _ _ _ _ _ _ ha hw).add (cost_line _ _ _ _ _ _
    (show |-B i| ≤ 1 by rwa [abs_neg]) hw)).mono (le_of_eq (by ring))

end Exciton.Cold
