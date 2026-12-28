module

public import Exciton.VortAll

/-! Finite marked shifts at one vertex and a summable integer face array on the same vertex. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

open Real Glaze
variable {C : Type} [Fintype C] {D R Λ : ℝ} {A : ι → ℝ}


structure Ink (ι C : Type) [Fintype C] (D R : ℝ) where
  blank : C
  turn : Equiv.Perm C
  tags : C → ℕ
  weight : C → ℝ
  write : C → ι → ℝ
  fixed : turn blank = blank
  pos : ∀ c, 0 < weight c
  unit : weight blank = 1
  even : ∀ c, weight (turn c) = weight c
  zero : write blank = 0
  odd : ∀ c, write (turn c) = -write c
  cap : ∀ c i, |write c i| ≤ R
  count : ∀ c, tags c = 0 → c = blank
  budget : ∑ c, weight c * exp (D * tags c) ≤ 27

abbrev LocalFaces (ι : Type) := ι → ι → ℤ
abbrev Entry (ι C : Type) := LocalFaces ι × C

def squares (q : LocalFaces ι) := ∑ i, ∑ j, (q i j).natAbs^2

omit [DecidableEq ι] in
theorem squares_zero {q : LocalFaces ι} (h : squares q = 0) : q = 0 := by
  funext i j
  have hu := (single_le_sum (f:=fun k => (q i k).natAbs^2)
    (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
    (single_le_sum (f:=fun a => ∑ k, (q a k).natAbs^2) (fun _ _ => Nat.zero_le _) (mem_univ i))
  change (q i j).natAbs^2 ≤ squares q at hu
  have hv : (q i j).natAbs ≤ (q i j).natAbs^2 := Nat.le_self_pow (by decide) _
  exact show q i j = 0 by omega

omit [DecidableEq ι] in
theorem travel_sq (q : LocalFaces ι) : Glaze.travel (Function.uncurry q) ≤ squares q := by
  rw [Glaze.travel,Fintype.sum_prod_type,squares]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => Nat.le_self_pow (by decide) _

omit [DecidableEq ι] in
theorem integer_floor (q : LocalFaces ι) :
    exp (-(squares q:ℝ)) ≤ Glaze.decay (Function.uncurry q) := by
  have hh : exp (-1) ≤ 1/2 := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.exp_one_gt_d9])
  have hu : exp (-(squares q:ℝ)) = exp (-1) ^ squares q := by
    rw [← exp_nat_mul]; simp
  rw [hu,Glaze.decay]
  exact (pow_le_pow_left₀ (exp_pos _).le hh _).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (travel_sq q))

omit [DecidableEq ι] in
theorem local_decay (hd : Fintype.card ι ≤ 3) (S : Finset (LocalFaces ι)) :
    ∑ q ∈ S, Glaze.decay (Function.uncurry q) ≤ 4^9 := by
  classical
  have hi : Function.Injective (@Function.uncurry ι ι ℤ) :=
    fun _ _ h => funext fun i => funext fun j => congrFun h (i,j)
  rw [← sum_image hi.injOn]
  refine (Glaze.lattice_sum _).trans (pow_le_pow_right₀ (by norm_num) ?_)
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul hd hd

end Exciton.Boreas.Vortex
