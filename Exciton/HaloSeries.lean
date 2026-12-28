module

public import Exciton.HaloMean

/-! A finite local decomposition with uniform bounds on each coefficient. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Knots

variable {I : Type} [DecidableEq I] {F : (I → ℝ) → ℝ} {K : I → I → ℝ}

variable [Fintype I] {x y u v a b : I → ℝ} {c d : ℝ} {S : Finset I}
variable {i j : I} {T B : Finset I} {k : ℕ} {r : ℝ}

variable {l : I → I → ℕ} {ε : ℝ}

structure SmallPiece (l : I → I → ℕ) (i : I) (k : ℕ) (ε : ℝ)
    (F : (I → ℝ) → ℝ) : Prop where
  rigid : Rigid F
  cycle : Cycle F
  near : ∀ x y : I → ℝ, (∀ j, l i j ≤ k+1 → x j = y j) → F x = F y
  small : ∀ t, |F t| ≤ ε*(1/16:ℝ)^k
  flat : FlatBound F (fun _ _ => ε*(1/16:ℝ)^k)

def LocalSeries (l : I → I → ℕ) (ε : ℝ) (F : (I → ℝ) → ℝ) :=
  ∃ (m : ℕ) (H : I → ℕ → (I → ℝ) → ℝ), (∀ i k, SmallPiece l i k ε (H i k)) ∧
    ∀ t, F t = F 0 + ∑ i, ∑ k ∈ range (m+1), H i k t

theorem make_series (hl : ∀ i, l i i = 0) (hf : Cycle F) (hr : Rigid F)
    (hb : ∀ (i : I) (S : Finset I) (k : ℕ),
      (∀ t, |layerAt F l i S k t| ≤ ε*(1/16:ℝ)^k) ∧
      FlatBound (layerAt F l i S k) (fun _ _ => ε*(1/16:ℝ)^k)) :
    LocalSeries l ε F := by
  let m := ∑ i, ∑ j, l i j
  have hm (i j : I) : l i j ≤ m+1 := by
    exact le_trans (single_le_sum (s:=univ) (f:=l i) (fun _ _ => Nat.zero_le _) (mem_univ j))
      ((single_le_sum (s:=univ) (f:=fun i => ∑ j, l i j)
        (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (Nat.le_succ m))
  obtain ⟨A,hA⟩ := assemble F hr l m hm
  exact ⟨m,fun i => layerAt F l i (A i),fun i k =>
    ⟨layer_rigid hf hr _ _ _,layer_cycle hf _ _ _,fun _ _ => layer_bound (hl i),
      (hb i _ k).1,(hb i _ k).2⟩,hA⟩

end Knots

end Exciton
