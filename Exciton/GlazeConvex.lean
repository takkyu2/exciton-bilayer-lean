module

public import Exciton.GlazeGraph

/-! The graph constraint is closed under arbitrary finite mixtures. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

variable {I : Type} {s : Finset I} {p : I → ℝ}

def margin (W B : E →ₗ[ℝ] E) (d c : ℝ) (x q : E) : ℝ :=
  d^2*(‖W (x+B q)‖^2+c^2)-‖W q‖^2

def tangent (W B : E →ₗ[ℝ] E) (d : ℝ) (x b : E) : E →ₗ[ℝ] ℝ :=
  (2*d^2) • ((innerₛₗ ℝ (W (x+B b))).comp (W.comp B)) -
    2 • ((innerₛₗ ℝ (W b)).comp W)

theorem Fits.support (h : Fits W B d) (x b q : E) :
    margin W B d c x q ≤ margin W B d c x b + tangent W B d x b (q-b) := by
  let a := q-b
  have hh : q = b + a := by dsimp [a]; abel
  rw [show q-b = a by rfl,hh]
  unfold margin tangent
  rw [map_add B,← add_assoc,map_add W (x+B b),map_add W b,norm_add_sq_real,norm_add_sq_real]
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    innerₛₗ_apply_apply,smul_eq_mul,two_smul,LinearMap.add_apply]
  linarith only [h a]

theorem margin_nonneg : Graph W B A z d c ↔ ∀ y, 0 ≤ margin W B d c (y-z) (A y) := by
  unfold Graph margin
  simp only [sub_add_eq_add_sub,sub_nonneg]

theorem Fits.mix (h : Fits W B d) (hp : ∀ i ∈ s, 0 ≤ p i) (hs : ∑ i ∈ s, p i = 1)
    (q : I → E) (hq : ∀ i ∈ s, 0 ≤ margin W B d c x (q i)) :
    0 ≤ margin W B d c x (∑ i ∈ s, p i • q i) := by
  let b := ∑ i ∈ s, p i • q i
  let T := tangent W B d x b
  have hm : ∑ i ∈ s, p i • (q i - b) = 0 := by
    simp only [smul_sub,sum_sub_distrib,← sum_smul,hs,one_smul]
    exact sub_self b
  have h₀ : 0 ≤ ∑ i ∈ s, p i * (margin W B d c x b + T (q i - b)) :=
    sum_nonneg fun i hi => mul_nonneg (hp i hi) ((hq i hi).trans (h.support x b (q i)))
  simp only [mul_add,sum_add_distrib,← sum_mul,hs,one_mul] at h₀
  have he : ∑ i ∈ s, p i * T (q i - b) = 0 := by
    simpa only [map_sum,map_smul,smul_eq_mul,map_zero] using congrArg T hm
  rw [he,add_zero] at h₀
  exact h₀

theorem Graph.mix (h : Fits W B d) (hp : ∀ i ∈ s, 0 ≤ p i) (hs : ∑ i ∈ s, p i = 1)
    {G : I → E → E} (hg : ∀ i ∈ s, Graph W B (G i) z d c) :
    Graph W B (fun y => ∑ i ∈ s, p i • G i y) z d c :=
  margin_nonneg.mpr fun y => h.mix hp hs (fun i => G i y)
    (fun i hi => margin_nonneg.mp (hg i hi) y)

theorem Graph.pair (h : Fits W B d) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u+v=1)
    (ha : Graph W B A z d c) (hf : Graph W B F z d c) :
    Graph W B (fun y => u • A y + v • F y) z d c := by
  have hh := Graph.mix (s:=univ) (p:=fun i : Bool => if i then u else v)
    (G:=fun i => if i then A else F) h (by intro i _; cases i <;> assumption)
    (by simpa using hs) (by intro i _; cases i <;> assumption)
  simpa using hh

end Exciton.Glaze
