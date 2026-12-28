module

public import Exciton.WindingRow
public import Exciton.LoopTest

/-! Strict comparison in every nonzero physical direction on the finite torus. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Winding

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {S : ι → ℕ}
    [∀ i, NeZero (S i)] {w : Edge S → ℝ} {r : ι → ℝ} {U β : ℝ} {m : ℕ}

theorem rung (hS : ∀ i, 3 ≤ S i) (hw : ∀ e, 0 < w e) (m : ℕ)
    (U β : ℝ) (r : ι → ℝ) (i : ι) (k : ℕ) (hk : k < S i) :
    retain (grid w) m U β (seam S r) (fun s => mark (if k+1 = S i then r i else 0) s •
      O m (row S i (k+1)) (row S i k)) := by
  let e : Edge S := (row S i k,i)
  have ht : seam S r e = (if k+1 = S i then r i else 0) := by
    simp only [seam,e,row,Pi.single_eq_same,ZMod.val_natCast_of_lt hk]
  have h := retain_edge (e:=e) (proper hS w) m U β (seam S r)
    (fun _ h k => separate hS h k) (fun _ h => no_reverse hS h) (hw e)
  rw [ht] at h
  simpa only [grid,e,next_row] using h

theorem segment (hS : ∀ i, 3 ≤ S i) (hw : ∀ e, 0 < w e) (m : ℕ)
    (U β : ℝ) (r : ι → ℝ) (i : ι) {k : ℕ} (hk : 0 < k) (hl : k < S i) :
    retain (grid w) m U β (seam S r) (fun s => mark 0 s •
      O m (row S i k) (row S i 0)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have h := rung hS hw m U β r i k (by omega)
    rw [ite_eq_right (show k+1 ≠ S i by omega)] at h
    by_cases he : k = 0
    · subst k; exact h
    have hh := relay h (ih (by omega) (by omega))
    rw [add_zero,ite_eq_right (row_ne hk hl),sub_zero] at hh
    exact hh

theorem strict_seam (hS : ∀ i, 3 ≤ S i) (hw : ∀ e, 0 < w e) (hm : 0 < m)
    (hv : m < Fintype.card (Point S)) (hu : 0 < U) (hb : 0 < β) (hr : r ≠ 0) :
    curvature (grid w) m U β (seam S r) (seam S r) <
      curvature (grid w) m U β (seam S r) (-seam S r) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hr
  have hs := hS i
  let k := S i - 1
  have hk : 0 < k := by unfold k; omega
  have hl : k < S i := by unfold k; omega
  have he : k+1 = S i := by unfold k; omega
  have h := rung hS hw m U β r i k hl
  rw [ite_eq_left he,he,row_period] at h
  have hh := relay h (segment hS hw m U β r i hk hl)
  simp only [add_zero,ite_true] at hh
  exact cycle (proper hS w) hm hv hu hb (row_ne hk hl).symm hi hh

theorem strict_response (hS : ∀ i, 3 ≤ S i) (hw : ∀ e, 0 < w e) (hm : 0 < m)
    (hv : m < Fintype.card (Point S)) (hu : 0 < U) (hb : 0 < β) (hr : r ≠ 0) :
    stiffness w m U β r r < stiffness w m U β r (-r) := by
  have he : angle S (-r) = -angle S r := by ext; simp [angle]
  have hn : angle S r ≠ 0 := by
    intro hz
    apply hr
    funext i
    have h : (S i:ℝ) * r i = 0 := congrFun hz i
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast (NeZero.ne (S i)))
  rw [stiffness,stiffness,he,seam_neg]
  exact div_lt_div_of_pos_right (strict_seam hS hw hm hv hu hb hn) (by positivity)

end Winding

end Exciton
