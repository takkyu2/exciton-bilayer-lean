module

public import Exciton.Seam

/-! Physical stiffness in an arbitrary direction. The twist in coordinate i is the phase gradient times its physical length. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
open Weak

theorem second_scale {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (b : ℝ) :
    deriv (deriv (fun x : ℝ => f (x * b))) 0 = b ^ 2 * deriv (deriv f) 0 := by
  have h (x : ℝ) : HasDerivAt (fun y => y * b) b x := by
    simpa only [one_mul] using (hasDerivAt_id' x).mul_const b
  have h₁ : deriv (fun x : ℝ => f (x * b)) = fun x => deriv f (x * b) * b := by
    funext x
    exact (((hf.differentiable (by norm_num)) (x*b)).hasDerivAt.comp x (h x)).deriv
  rw [h₁]
  have he := ((((deriv_smooth hf (0*b)).hasDerivAt.comp 0 (h 0))).mul_const b).deriv
  simp only [Function.comp_apply,zero_mul] at he
  rw [he]
  ring

theorem curvature_scale {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] (g : Net X E)
    {m : ℕ} (hm : m ≤ Fintype.card X) (U β b : ℝ) (A B : E → ℝ) :
    curvature g m U β (b • A) (b • B) = b ^ 2 * curvature g m U β A B := by
  simpa only [curvature,smul_smul] using second_scale (free_smooth g hm U β A B) b

variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]

variable {S : ι → ℕ} [∀ i, NeZero (S i)] {m n : ℕ} {β h : ℝ}

def angle (S : ι → ℕ) (r : ι → ℝ) (i : ι) := (S i:ℝ) * r i

def stiffness (w : Edge S → ℝ) (m : ℕ) (U β : ℝ) (r s : ι → ℝ) :=
  curvature (grid w) m U β (seam S (angle S r)) (seam S (angle S s)) /
    (Fintype.card (Point S) : ℝ)

def scaled (S : ι → ℕ) [∀ i, NeZero (S i)] (r : ι → ℝ) (i : ι) :=
  angle S r i / Fintype.card (Point S)

theorem scaled_le {r : ι → ℝ} (hr : ∀ i, |r i| ≤ 1) (i : ι) : |scaled S r i| ≤ 1 := by
  have h := single_le_prod (s := univ) (f := S) (fun j _ => NeZero.pos (S j)) (mem_univ i)
  rw [← card_point] at h
  rw [scaled,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card (Point S))),div_le_iff₀ (by positivity),one_mul,
    angle,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (hr i)).trans (by exact_mod_cast h)

theorem stiffness_scaled (w : Edge S → ℝ) (hm : m ≤ Fintype.card (Point S))
    (U β : ℝ) (r s : ι → ℝ) :
    stiffness w m U β r s = Fintype.card (Point S) *
      curvature (grid w) m U β (seam S (scaled S r)) (seam S (scaled S s)) := by
  have h (q : ι → ℝ) : angle S q = (Fintype.card (Point S) : ℝ) • scaled S q := by
    funext i
    rw [Pi.smul_apply,smul_eq_mul,scaled,mul_div_cancel₀ _ (by positivity)]
  rw [stiffness,h r,h s,seam_smul,seam_smul,curvature_scale _ hm]
  field_simp

def allowed (P : ι → ℕ) (β h : ℝ) : Prop :=
  12 * |β| * h ≤ Expansion.allowance (2 * incidenceBound P)

def Crossing (P N : ι → ℕ) [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
    (w : Bond P N → ℝ) (h : ℝ) := ∀ e ∈ face P N, |w e| ≤ h

theorem box_cluster {w : Bond P N → ℝ} (hL : ∀ i, 3 ≤ P i * N i)
    (hm : m ≤ Fintype.card (Box P N)) (U : ℝ) (A : Bond P N → ℝ)
    (hc : Crossing P N w h) (hb : allowed P β h) (x y : Box P N) :
    ‖G (grid w) m U β A x y‖ ≤ 9 / 2 ^ distance (cell P N x) (cell P N y) := by
  refine cluster (proper hL w) hm U A (internal w) (incident w) ?_
    (distance_lip w (cell P N x)) (distance_same _) y
  intro e he
  change 4 * |β| * |w e| ≤ _
  exact (mul_le_mul (by nlinarith [abs_nonneg β]) (hc e he) (abs_nonneg _) (by positivity)).trans hb

theorem box_stiffness {w : Bond P N → ℝ} (hL : ∀ i, 3 ≤ P i * N i)
    (hm : m ≤ Fintype.card (Box P N)) (U : ℝ) (hc : Crossing P N w h)
    (hh : 0 ≤ h) (hb : 0 < β) (hw : allowed P β h) (hn : ∀ i, n ≤ N i)
    {r s : ι → ℝ} (hr : ∀ i, |r i| ≤ 1) (hs : ∀ i, |s i| ≤ 1) :
    |stiffness w m U β r s| ≤
      Fintype.card (Box P N) * responseBound (incidenceBound P) n (face P N).card h := by
  rw [stiffness_scaled w hm,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine response (proper hL w) hm U hb (internal w) (incident w)
    (twist (scaled_le hr)) (twist (scaled_le hs)) (exact_seam w hn _) (exact_seam w hn _)
    ?_ hh hc
  intro i hi
  exact (mul_le_mul_of_nonneg_left (hc i hi) (by positivity)).trans hw

end Torus
end Exciton
