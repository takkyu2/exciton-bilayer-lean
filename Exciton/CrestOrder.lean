module

public import Exciton.CrestAverage

/-! The same order of restoration for every value of the source. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Knots

variable {I : Type} [DecidableEq I] {F : (I → ℝ) → ℝ} {K : I → I → ℝ}

variable [Fintype I] {x y u v a b : I → ℝ} {c d : ℝ} {S : Finset I}

open Glide
variable {G : ℂ → (I → ℝ) → ℝ} {l : I → I → ℕ} {i : I} {k : ℕ}
   {ρ ξ η : ℝ}

def pre (I : Type) [DecidableEq I] [Fintype I] := Classical.choose (restore_order (univ : Finset I))

def depth (l : I → I → ℕ) := ∑ i, ∑ j, l i j

theorem fixed_order (hr : Rigid F) (l : I → I → ℕ) (t : I → ℝ) :
    F t = F 0 + ∑ i, ∑ n ∈ range (depth l+1), layerAt F l i (pre I i) n t := by
  let k := depth l
  have hl (i j : I) : l i j ≤ k+1 := by
    exact le_trans (single_le_sum (s:=univ) (f:=l i) (fun _ _ => Nat.zero_le _) (mem_univ j))
      ((single_le_sum (s:=univ) (f:=fun i => ∑ j, l i j)
        (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (Nat.le_succ k))
  have he (i : I) : nearBy l i (pre I i) k = (pre I) i := filter_true_of_mem (fun j _ => hl i j)
  have hc (c : ℝ) : F (fun _ => c) = F 0 := by simpa using hr 0 c
  have h₁ : limb F univ t = F t := by
    have hh (c) : pool univ t c = t := by ext; simp [pool]
    simp only [limb,hh,avg_const]
  have h₂ : limb F ∅ t = F 0 := by
    have hh (c) : pool ∅ t c = (fun _ => c) := by ext; simp [pool]
    simp only [limb,hh,hc,avg_const]
  have hh := Classical.choose_spec (restore_order (univ : Finset I)) (fun S => limb F S t)
  change F t = F 0 + ∑ i, ∑ n ∈ range (k+1), layerAt F l i (pre I i) n t
  simp only [layers,raiseAt,he]
  rw [h₁,h₂] at hh
  unfold pre
  rw [hh]
  ring
end Knots

end Exciton
