module

public import Exciton.Power
public import Exciton.Metric

/-! Algebraic upper bound in the same coordinates, metric and fixed sector as the periodic arrays. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus

open Plane
variable {ι : Type} [DecidableEq ι] {S : ι → ℕ} [∀ i, NeZero (S i)]
    (e : Bool ≃ ι)

def chart (S : ι → ℕ) : Point S ≃ Site (S (e false)) (S (e true)) where
  toFun x := (x (e false),x (e true))
  invFun y := Pi.single (e false) y.1 + Pi.single (e true) y.2
  left_inv x := by
    funext i
    obtain ⟨b,rfl⟩ := e.surjective i
    cases b <;> simp
  right_inv y := by simp

def chartEdge (S : ι → ℕ) : Edge S ≃ Plane.Edge (S (e false)) (S (e true)) :=
  Equiv.prodCongr (chart e S) e.symm

omit [∀ i, NeZero (S i)] in
theorem chart_sub (x y : Point S) : chart e S (y-x) = chart e S y - chart e S x := rfl

omit [∀ i, NeZero (S i)] in
theorem chart_step (y : Edge S) :
    chart e S (tip y) = Plane.tip (chartEdge e S y) := by
  rcases y with ⟨x,i⟩
  obtain ⟨b,rfl⟩ := e.surjective i
  change (tip (x,e b) (e false),tip (x,e b) (e true)) =
    (x (e false),x (e true)) + Plane.step (e.symm (e b))
  cases b <;> simp [Plane.step,tip,unit]

omit [∀ i, NeZero (S i)] in
theorem chart_grad (w : Edge S → ℝ)
    (u : Site (S (e false)) (S (e true)) → ℝ) (y : Edge S) :
    grad (grid w) (u ∘ chart e S) y =
      grad (Plane.grid 0) u (chartEdge e S y) := by
  simp only [grad,grid,Function.comp_apply,chart_step]; rfl

variable [Fintype ι] {m : ℕ} {t β : ℝ}

omit [∀ i, NeZero (S i)] in
theorem chart_dist (x y : Point S) :
    distance x y = Plane.dist (chart e S x) (chart e S y) := by
  rw [distance,← e.sum_comp,Fintype.sum_bool,add_comm]; rfl

theorem radial (hs : ∀ i, 3 ≤ S i) (w : Edge S → ℝ)
    (ht : 0 ≤ t) (hw : ∀ i, |w i| ≤ t) (hm : m ≤ Fintype.card (Point S))
    (U : ℝ) (hb : 0 ≤ β) (A : Edge S → ℝ) (x y : Point S) :
    ‖G (grid w) m U β A x y‖ ≤
      (1 + (radius (chart e S y - chart e S x) : ℝ)) ^ (-exponent t β) := by
  let d := radius (chart e S y - chart e S x)
  let a := 4 * exponent t β
  let u (z : Site (S (e false)) (S (e true))) := shell d a (z-chart e S x)
  have he := exponent_pos ht hb
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ 1 := by
    unfold a exponent
    field_simp
    nlinarith [mul_nonneg ht hb]
  have hprice : 8 * (β * t) * a ≤ 1 / 2 := by
    unfold a exponent
    field_simp
    linarith
  have hu (v : Edge S) : |grad (grid w) (u ∘ chart e S) v| ≤ 1 := by
    rw [chart_grad]
    unfold u
    rw [grad_translate]
    exact shell_bound 0 d ha ha' _
  have hd : (u ∘ chart e S) y - (u ∘ chart e S) x = a * harmonicSum d := by
    simp [u,shell,d,harmonicSum]
  refine (gauge_dirichlet (proper hs w) hm U hb A x y _ hu hw).trans ?_
  rw [hd,Real.rpow_def_of_pos (by positivity)]
  apply Real.exp_le_exp.mpr
  have hsum : ∑ v, grad (grid w) (u ∘ chart e S) v ^ 2 ≤ 4 * a ^ 2 * harmonicSum d := by
    simp_rw [chart_grad]
    exact ((chartEdge e S).sum_comp (fun y => grad (Plane.grid 0) u y ^ 2)).le.trans
      (translated_energy 0 (chart e S x) d a)
  have hE := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2*β*t by positivity)
  have h₁ := mul_le_mul_of_nonneg_right hprice (mul_nonneg ha (harmonic_nonneg d))
  have h₂ := mul_le_mul_of_nonneg_left (harmonic_log d) he.le
  refine (sub_le_sub hE (le_refl (a * harmonicSum d))).trans ?_
  change _ ≤ Real.log (1+(d:ℝ)) * _
  unfold a at h₁ ⊢
  linarith only [h₁,h₂]

theorem algebraic (hi : Fintype.card ι = 2) (hs : ∀ i, 3 ≤ S i) (w : Edge S → ℝ)
    (ht : 0 ≤ t) (hw : ∀ i, |w i| ≤ t) (hm : m ≤ Fintype.card (Point S))
    (U : ℝ) (hb : 0 ≤ β) (A : Edge S → ℝ) (x y : Point S) :
    ‖G (grid w) m U β A x y‖ ≤ (1 + (distance x y:ℝ)) ^ (-(1 / (128 * (1 + β*t)))) := by
  let e := Fintype.equivOfCardEq (α := Bool) (β := ι) (by simp [hi])
  let r := radius (chart e S y - chart e S x)
  have hd : (distance x y : ℝ) ≤ 2 * r := by
    exact_mod_cast (show distance x y ≤ 2 * r by
      rw [chart_dist e]
      simp only [Plane.dist,r,radius,Prod.fst_sub,Prod.snd_sub]; omega)
  have h₁ : 1 + (distance x y : ℝ) ≤ (1 + (r:ℝ))^2 := by
    nlinarith [sq_nonneg (r:ℝ)]
  have h₂ := Real.log_le_log (by positivity) h₁
  rw [Real.log_pow,Nat.cast_ofNat] at h₂
  refine (radial e hs w ht hw hm U hb A x y).trans ?_
  rw [Real.rpow_def_of_pos (by positivity),Real.rpow_def_of_pos (by positivity),
    show 1/(128*(1+β*t)) = exponent t β / 2 by unfold exponent; field_simp; ring]
  exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right h₂ (exponent_pos ht hb).le])

end Torus

end Exciton
