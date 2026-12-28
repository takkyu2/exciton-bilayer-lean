module

public import Exciton.VortOrbit

/-! Exchange a finite choice of labels with the summable winding series. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Glaze Real

theorem exchange_finite {I J K : Type} [Fintype I] [Fintype J] {g : I × K → ℝ}
    (h : Summable g) (f : I → J → K → ℝ) (hf : ∀ i j k, 0 ≤ f i j k)
    (hg : ∀ i k, g (i,k) = ∑ j, f i j k) :
    ∑' z, g z = ∑ i, ∑ j, ∑' k, f i j k := by
  rw [h.tsum_prod,tsum_fintype]
  apply sum_congr rfl
  intro i _
  have hs (j) (_ : j ∈ univ) : Summable (f i j) :=
    .of_nonneg_of_le (hf i j) (fun k => by
      rw [hg]
      exact single_le_sum (f:=fun a => f i a k) (fun a _ => hf i a k) (mem_univ j))
      (h.prod_factor i)
  simp_rw [hg]
  exact Summable.tsum_finsetSum hs

theorem exchange_exp {I J K : Type} [Fintype I] [Fintype J] {g : I × K → ℝ}
    (h : Summable g) (f : I → J → K → ℝ) (hf : ∀ i j k, 0 ≤ f i j k)
    {c : ℝ} (hc : 0 < c) (a : I → ℝ) (b : J → ℝ)
    (hg : ∀ i k, g (i,k) = exp (a i) * ∑ j, exp (-b j) * (c * f i j k)) :
    ∑' z, g z = c * ∑ i, exp (a i) * ∑ j, exp (-b j) * ∑' k, f i j k := by
  let v i j k := exp (a i) * (exp (-b j) * (c * f i j k))
  have he (i j k) : 0 ≤ v i j k :=
    mul_nonneg (exp_pos _).le (mul_nonneg (exp_pos _).le (mul_nonneg hc.le (hf i j k)))
  rw [exchange_finite h v he (fun i k => by rw [hg,mul_sum])]
  simp only [v,tsum_mul_left,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

end Exciton.Boreas.Vortex
