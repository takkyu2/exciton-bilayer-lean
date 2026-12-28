module

public import Exciton.VortInk

/-! An explicit one-site bound on the total price of all nonzero labels. -/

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

variable (d : Ink ι C D R)


def Ink.emptyEntry : Entry ι C := (0,d.blank)

def Ink.mass (u : Entry ι C) := squares u.1 + d.tags u.2

def Ink.price (u : Entry ι C) : ℝ := 100*(d.mass u:ℝ) - D*d.tags u.2

def Ink.ceiling (u : Entry ι C) :=
  Glaze.decay (Function.uncurry u.1) * (d.weight u.2 * exp (D*d.tags u.2))

section
omit [DecidableEq ι]

theorem Ink.heavy {u : Entry ι C} (h : u ≠ d.emptyEntry) : 1 ≤ d.mass u := by
  by_contra! ht
  unfold Ink.mass at ht
  exact h (Prod.ext (squares_zero (by omega)) (d.count _ (by omega)))

theorem Ink.bound_one {u : Entry ι C} (h : u ≠ d.emptyEntry) :
    d.weight u.2 / exp (d.price u) ≤ (1/2:ℝ)^24*d.ceiling u := by
  have hm : (24:ℝ) + squares u.1 ≤ 100 * (d.mass u:ℝ) := by
    have h₁ := d.heavy h
    have h₂ : squares u.1 ≤ d.mass u := Nat.le_add_right _ _
    exact_mod_cast (show 24 + squares u.1 ≤ 100*d.mass u by omega)
  have hh : exp (-1) ≤ 1/2 := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.exp_one_gt_d9])
  have ht : exp (-(24:ℝ)) ≤ (1/2:ℝ)^24 := by
    have he : exp (-24) = exp (-1)^24 := by rw [← exp_nat_mul]; norm_num
    rw [he]; exact pow_le_pow_left₀ (exp_pos _).le hh _
  have hd : 0 ≤ Glaze.decay (Function.uncurry u.1) := by unfold Glaze.decay; positivity
  have hp := d.pos u.2
  calc
    _ = d.weight u.2 * exp (-d.price u) := by rw [exp_neg,div_eq_mul_inv]
    _ ≤ d.weight u.2 * exp (-(24:ℝ) + -(squares u.1:ℝ) + D*d.tags u.2) := by
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by unfold Ink.price; linarith)) hp.le
    _ ≤ d.weight u.2 * (((1/2:ℝ)^24*Glaze.decay (Function.uncurry u.1))*exp (D*d.tags u.2)) := by
      rw [exp_add,exp_add]
      gcongr
      exact integer_floor _
    _ = _ := by unfold Ink.ceiling; ring

theorem Ink.price_sum (hd : Fintype.card ι ≤ 3) (S : Finset (Entry ι C))
    (hs : d.emptyEntry ∉ S) :
    ∑ u ∈ S, d.weight u.2 / exp (d.price u) ≤ 2 := by
  classical
  let T := S.image Prod.fst
  have hu : S ⊆ T ×ˢ univ :=
    fun x hx => mem_product.mpr ⟨mem_image_of_mem _ hx,mem_univ _⟩
  have hp (u) : 0 ≤ d.ceiling u :=
    mul_nonneg (by unfold Glaze.decay; positivity) (mul_nonneg (d.pos _).le (exp_pos _).le)
  have ht : ∑ u ∈ T ×ˢ univ, d.ceiling u ≤ 4^9*27 := by
    simp only [sum_product,Ink.ceiling,← mul_sum,← sum_mul]
    exact mul_le_mul (local_decay hd T) d.budget
      (sum_nonneg fun _ _ => mul_nonneg (d.pos _).le (exp_pos _).le) (by positivity)
  refine (sum_le_sum (s:=S) (fun u h => d.bound_one (show u ≠ d.emptyEntry from
    fun he => hs (he ▸ h)))).trans ?_
  rw [← mul_sum]
  have hb := (sum_le_sum_of_subset_of_nonneg hu (fun x _ _ => hp x)).trans ht
  exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (1/2:ℝ)^24)).trans (by norm_num)

end

end Exciton.Boreas.Vortex
