module

public import Exciton.Chart

/-! A bounded-gradient logarithmic potential for arbitrary quadratic cost. -/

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

variable [Fintype ι] {β : ℝ}

def fee (β : ℝ) (x y : Point S) (v : Point S → ℝ) :=
  Real.exp (β * (∑ i, grad (grid (0 : Edge S → ℝ)) v i ^ 2) - 2*(v y - v x))

theorem shell_choice (hb : 0 ≤ β) (x y : Point S) :
    ∃ v, (∀ i, |grad (grid (0 : Edge S → ℝ)) v i| ≤ 1) ∧
      fee β x y v ≤ (1 + (radius (chart e S y - chart e S x) : ℝ)) ^ (-exponent 1 β) := by
  let w : Edge S → ℝ := 0
  let t : ℝ := 1
  have ht : 0 < t := zero_lt_one
  let d := radius (chart e S y - chart e S x)
  let a := 4 * exponent t β
  let u (z : Site (S (e false)) (S (e true))) := shell d a (z-chart e S x)
  have he := exponent_pos ht.le hb
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ 1 := by
    unfold a exponent
    field_simp
    nlinarith [mul_nonneg ht.le hb]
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
  refine ⟨_,hu,?_⟩
  unfold fee
  rw [hd,Real.rpow_def_of_pos (by positivity)]
  apply Real.exp_le_exp.mpr
  have hsum : ∑ v, grad (grid w) (u ∘ chart e S) v ^ 2 ≤ 4 * a ^ 2 * harmonicSum d := by
    simp_rw [chart_grad]
    exact ((chartEdge e S).sum_comp (fun y => grad (Plane.grid 0) u y ^ 2)).le.trans
      (translated_energy 0 (chart e S x) d a)
  have hE := mul_le_mul_of_nonneg_left hsum (show 0 ≤ β by positivity)
  have h₁ := mul_le_mul_of_nonneg_right hprice (mul_nonneg ha (harmonic_nonneg d))
  have h₂ := mul_le_mul_of_nonneg_left (harmonic_log d) he.le
  refine (sub_le_sub hE (le_refl (2 * (a * harmonicSum d)))).trans ?_
  change _ ≤ Real.log (1+(d:ℝ)) * _
  have h₃ := mul_nonneg he.le (harmonic_nonneg d)
  change _ ≤ Real.log (1+(d:ℝ)) * (-exponent t β)
  unfold a t at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

theorem fee_choice (hi : Fintype.card ι = 2) (hb : 0 ≤ β) (x y : Point S) :
    ∃ v, (∀ i, |grad (grid (0 : Edge S → ℝ)) v i| ≤ 1) ∧
      fee β x y v ≤ (1 + (distance x y:ℝ)) ^ (-(1 / (128 * (1 + β)))) := by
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
  obtain ⟨v,hv,h⟩ := shell_choice e hb x y
  refine ⟨v,hv,h.trans ?_⟩
  rw [Real.rpow_def_of_pos (by positivity),Real.rpow_def_of_pos (by positivity),
    show 1/(128*(1+β)) = exponent 1 β / 2 by unfold exponent; field_simp; ring]
  exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right h₂ (exponent_pos zero_le_one hb).le])

end Torus

end Exciton
