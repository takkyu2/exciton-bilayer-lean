module

public import Exciton.GaleLine
public import Exciton.GaleMark

/-! Control the remaining integral without measuring angle differences near stopped groups. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Glaze MeasureTheory Filter Topology Real
variable {A : ι → ℝ} {Λ D R α β γ ε : ℝ} {φ ψ f g : Wind N → ℝ}
    {p w : Wind N} {l₀ : List (Wind N)} {B : ℕ}

variable {G : Wind N → Wind N} {H : Wind N → Wind N →ₗ[ℝ] Wind N}
    {b₀ : List (Wind N)}

theorem final_star (hd : Fintype.card ι = 3) (hw : regular N) (ha : Coeff A) (hc : Cold B D R Λ)
    (hh : b₀.length ≤ 1) (hm : Patch A univ (l₀++b₀))
    (hj : Jet ψ G H (1/16)) (h₁ : ∀ p ∈ zone A X, f p = shell ψ (cap l₀ p))
    (h₂ : ∀ p ∈ zone A X, dot (cap l₀ p) (G 0) = 0) (x y : Point N) :
    pool b₀ (fun p => deficit A Λ x y p * f p) 0 ≤ 1/125000 * pool b₀ f 0 := by
  cases b₀ with
  | nil =>
    have he := h₁ 0 (zone A X).zero_mem
    simp only [pool,deficit_zero,zero_mul,he]
    exact mul_nonneg (by norm_num) (shell_pos ..).le
  | cons p b =>
    have hb : b = [] := by simpa using hh
    subst b
    have hp : p ∈ l₀ ++ [p] := List.mem_append.mpr (Or.inr List.mem_cons_self)
    have hq := patch_member hm hp X
    have he : cap l₀ p = p := hm.frame.cross List.mem_cons_self
    have ht (t : ℝ) : f (t • p) = shell ψ (t • p) := by
      rw [h₁ _ ((zone A X).smul_mem _ hq),map_smul,he]
    have hz := h₂ _ hq
    rw [he] at hz
    simp only [pool,zero_add,ht]
    exact deficit_line hj (hm.frame.unit _ hp) hz hc (pairSignal_bound hd hw ha hm hp x y)

end Exciton.Boreas.Vortex
