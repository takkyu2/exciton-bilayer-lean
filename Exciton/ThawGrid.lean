module

public import Exciton.ThawChart
public import Exciton.ThawMass

/-! Test the comparison against arbitrarily fine finite angular meshes. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex.Drift
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Filter Topology
variable {I : Type} [Fintype I] {c d β : ℝ}
    {F G H : (Point N → ℝ) → ℝ} {A B C : I → (Point N → ℝ) → ℝ}

theorem test_grid {X Y Z : I → (Point N → ℝ) → ℝ}
    (h : ∀ j t, X j t+Y j t-c*Z j t ≤ d*(A j t+B j t-β*C j t)) (m : ℕ) :
    gridAvg m (fun t => ∑ j, X j t) + gridAvg m (fun t => ∑ j, Y j t) -
      c*gridAvg m (fun t => ∑ j, Z j t) ≤ d*∑ j, (gridAvg m (A j)+gridAvg m (B j)-β*gridAvg m (C j)) := by
  simp only [gridAvg,← mul_div_assoc,← add_div,← sub_div,← sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh := sum_le_sum (s:=univ) fun f (_ : f ∈ (univ : Finset (Point N → Fin m))) =>
    sum_le_sum (s:=univ) fun j _ => h j (gridAngle m f)
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at hh ⊢
  rw [sum_comm (f:=fun j f => A j (gridAngle m f)),sum_comm (f:=fun j f => B j (gridAngle m f)),
    sum_comm (f:=fun j f => C j (gridAngle m f))]
  exact hh

theorem test_limit {a b c : I → ℝ}
    (ha : ∀ j, Tendsto (fun m => gridAvg m (A j)) atTop (𝓝 (a j)))
    (hb : ∀ j, Tendsto (fun m => gridAvg m (B j)) atTop (𝓝 (b j)))
    (hc : ∀ j, Tendsto (fun m => gridAvg m (C j)) atTop (𝓝 (c j)))
    (he : ∀ j, a j+b j ≤ β*c j) (hd : 0 ≤ d) {x : ℝ}
    (h : ∀ᶠ m in atTop, x ≤ d*∑ j, (gridAvg m (A j)+gridAvg m (B j)-β*gridAvg m (C j))) :
    x ≤ 0 := by
  have ht := tendsto_finsetSum univ fun j _ => ((ha j).add (hb j)).sub ((hc j).const_mul β)
  exact (ge_of_tendsto (ht.const_mul d) h).trans (mul_nonpos_of_nonneg_of_nonpos hd
    (sum_nonpos fun j _ => sub_nonpos.mpr (he j)))

end Exciton.Boreas.Vortex.Drift
