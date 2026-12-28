module

public import Exciton.Moments
public import Exciton.ThermalTest

/-! Centered oriented number operators, their commutation with the full generator and the two source derivatives. -/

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
variable {b s : Bool}

def countMatrix (d : Pairing X) (b : Bool) := diagonal (component (qsum d) b)

def gauge (d : Pairing X) (b s : Bool) (x : ℝ) :=
  diagonal fun t => (direction s:ℂ) * (component (qsum d) b t - ↑x)

omit [Fintype X] in
theorem gauge_hermitian (d : Pairing X) (b s : Bool) (x : ℝ) :
    (gauge d b s x).IsHermitian := by
  simp [Matrix.IsHermitian,gauge,component]

theorem gauge_comm (hm : Moves d K 0) (β : ℝ) (z : Source) (b s : Bool) (x : ℝ) :
    Commute (gauge d b s x) (shifted d K β z) := by
  rw [Commute,SemiconjBy,gauge]
  ext i j
  rw [diagonal_mul,mul_diagonal]
  by_cases he : shifted d K β z i j = 0
  · simp [he]
  have h : Moves d (shifted d K β z) 0 := hm.add ((Moves.diag _).real _)
  simp only [component,h i j he,add_zero,mul_comm]

theorem gauge_bracket (hx : d.high x = s) (b : Bool) (r : ℝ) :
    bracket (gauge d b s r) (bit (x,b) true) = bit (x,b) true := by
  ext i j
  change (gauge d b s r * bit (x,b) true - bit (x,b) true * gauge d b s r) i j = _
  rw [gauge,Matrix.sub_apply,diagonal_mul,mul_diagonal]
  by_cases he : bit (x,b) true i j = 0
  · simp [he]
  rw [component,component,bit_moves d (x,b) true i j he]
  cases b <;> cases s <;> simp [direction,ch,hx,tag,Orbital.read] <;> ring

omit [Fintype X] in
theorem rate_face (hx : d.high x = s) (hc : cost d x = 1) (hb : β ≠ 0) (b : Bool) :
    rate d β (faceSource β b s) (x,b) = ↑(9/10:ℝ) := by
  have hb' := Complex.ofReal_ne_zero.mpr hb
  simp only [rate,faceSource,hc,ch,hx,Complex.real_smul]
  cases s <;> simp [couple_tag,couple_neg,direction] <;> field_simp [hb'] <;> ring

theorem gauge_trace (hm : Moves d K 0) (hb : β ≠ 0) (z : Source) (b s : Bool) (x : ℝ) :
    let W := shifted d K β z
    (exp (β • W) * gauge d b s x * gauge d b s x).trace =
      spread (qsum d) (weights K β) b x z := by
  dsimp only
  rw [shift_heat hm hb]
  simp only [gauge,source,exp_entries,spread,series,weights,trace,diag_apply,
    mul_diagonal,diagonal_mul]
  refine sum_congr rfl fun i _ => ?_
  cases s <;> simp [direction] <;> ring

omit [Fintype X] in
theorem face_hermitian (h : K.IsHermitian) (d : Pairing X) (β : ℝ) (b s : Bool) :
    (shifted d K β (faceSource β b s)).IsHermitian := by
  refine h.add (herm_real ?_ _)
  simp [Matrix.IsHermitian,source,faceSource,couple_axes]

theorem count_trace (hm : Moves d K 0) (hb : β ≠ 0) (z : Source) (b : Bool) :
    (exp (β • shifted d K β z) * countMatrix d b).trace =
      total (qsum d) (weights K β) b z := by
  rw [shift_heat hm hb]
  simp [countMatrix,weights,source,exp_entries,total,series,trace,diagonal_mul,mul_diagonal,
    mul_assoc]

theorem count_expand (d : Pairing X) (b : Bool) :
    countMatrix d b = ∑ x, (dir d x:ℂ) • (bit (x,b) true * bit (x,b) false) := by
  have he (x : X) : bit (x,b) true * bit (x,b) false = diagonal
      (fun s : Space X => if (x,b) ∈ s then (1:ℂ) else 0) := by simpa using bit_number (x,b) true
  ext i j
  rw [countMatrix,diagonal_apply,Matrix.sum_apply]
  by_cases hij : i = j
  · subst j
    simp [component,read_qsum,rawCount,he,mul_ite]
  simp [he,hij]

theorem count_cost (K : Op (Mode X)) (d : Pairing X) (b : Bool) :
    Cost K 0 (countMatrix d b) (4 * Fintype.card X) := by
  rw [count_expand]
  refine (Cost.sum _ (g := fun _ => 4) ?_).mono (by simp [mul_comm])
  intro i _
  apply (((Cost.bit _ true).prod (Cost.bit _ false)).smul _).mono
  unfold dir
  split <;> norm_num

end Exciton.Cold
