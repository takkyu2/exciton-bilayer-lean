module

public import Exciton.Fugacity

/-! Scalar moment identities for the two independent integer charges. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Orbital
variable {J : Type} [Fintype J] {q : J → Q} {p : J → ℂ} {z : Source} {β C M : ℝ} {b s : Bool}

def axes (b : Bool) (x y : ℂ) : Source := fun a => if a = b then x else y

@[simp] theorem axes_self (b : Bool) (x y : ℂ) : axes b x y b = x := by simp [axes]
@[simp] theorem axes_alt (b : Bool) (x y : ℂ) : axes b x y (!b) = y := by cases b <;> simp [axes]

theorem axes_eq (z : Source) (b : Bool) : axes b (z b) (z (!b)) = z := by
  funext a
  cases a <;> cases b <;> simp [axes]

theorem axes_rev (b : Bool) (x y : ℂ) : axes b x y = axes (!b) y x := by
  funext a
  cases a <;> cases b <;> simp [axes]

theorem strip_axes {x y : ℂ} (b : Bool) (hx : |x.re| ≤ 99*β/100) (hy : |y.re| ≤ 99*β/100) :
    Strip β (axes b x y) := by
  intro a
  unfold axes
  split <;> assumption

theorem couple_axes (q : Q) (b : Bool) (x y : ℂ) :
    couple (axes b x y) q = x * (read b q:ℂ) + y * (read (!b) q:ℂ) := by
  cases b <;> simp [couple,Orbital.read,axes,add_comm]

def direction (s : Bool) : ℝ := if s then 1 else -1

@[simp] theorem abs_direction (s : Bool) : |direction s| = 1 := by
  cases s <;> norm_num [direction]

def faceSource (β : ℝ) (b s : Bool) := axes b ↑(direction s * (β/10)) 0

theorem face_strip (hb : 0 ≤ β) (b s : Bool) : Strip β (faceSource β b s) := by
  apply strip_axes
  · rw [Complex.ofReal_re,abs_mul,abs_direction,abs_of_nonneg (by positivity : 0 ≤ β/10)]
    linarith
  simp; linarith

def component (q : J → Q) (b : Bool) (i : J) : ℂ := (read b (q i):ℂ)

def total (q : J → Q) (p : J → ℂ) (b : Bool) (z : Source) :=
  series q (fun i => p i * component q b i) z

def mean (q : J → Q) (p : J → ℂ) (b : Bool) (z : Source) :=
  total q p b z / series q p z

def spread (q : J → Q) (p : J → ℂ) (b : Bool) (x : ℂ) (z : Source) :=
  series q (fun i => p i * (component q b i - x)^2) z

theorem series_deriv (q : J → Q) (p : J → ℂ) (b : Bool) (x y : ℂ) :
    HasDerivAt (fun w => series q p (axes b w y)) (total q p b (axes b x y)) x := by
  unfold series total
  unfold series
  refine HasDerivAt.fun_sum fun i _ => ?_
  simp only [couple_axes,component]
  have h := ((((hasDerivAt_id' x).mul_const (read b (q i):ℂ)).add_const
    (y * (read (!b) (q i):ℂ))).cexp).mul_const (p i)
  convert h using 1
  ring

theorem spread_center (q : J → Q) (p : J → ℂ) (b : Bool) (z : Source) (x : ℂ) :
    spread q p b x z = total q (fun i => p i * component q b i) b z -
      2*x * total q p b z + x^2 * series q p z := by
  simp only [spread,total,series,Finset.mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem mean_deriv {x y : ℂ} (h : series q p (axes b x y) ≠ 0) :
    let w := axes b x y
    HasDerivAt (fun t => mean q p b (axes b t y))
      (spread q p b (mean q p b w) w / series q p w) x := by
  dsimp only
  rw [spread_center,mean]
  have hh := (series_deriv q (fun i => p i * component q b i) b x y).div
    (series_deriv q p b x y) h
  change HasDerivAt (fun t => total q p b (axes b t y) / series q p (axes b t y))
    ((_ * series q p (axes b x y) - total q p b (axes b x y) * total q p b (axes b x y)) /
      series q p (axes b x y)^2) x at hh
  convert hh using 1 <;> try rfl
  field_simp
  ring

end Exciton.Cold
