module

public import Exciton.EchoRatio
public import Exciton.EchoCost

/-! Decay of the influence of arbitrary changes beyond a graph neighborhood. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Knots

open Expansion Census
variable {I : Type} [DecidableEq I] {J K S T : Finset I} {i : I}
    {G : I → Finset I} {W : Finset I → ℂ} {ε : ℝ} {D : ℕ}

open Filter Topology
variable {Y Y' : ℕ → Finset I → ℂ} {z w : ℂ}

variable {W' : Finset I → ℂ} {k : ℕ} {R : ℕ → I → Prop}

namespace Buffer
variable (h : Buffer G R)
include h

omit [DecidableEq I] in
theorem initial (hi : R (k+1) i) : R 1 i := by
  induction k with
  | zero => exact hi
  | succ k ih => exact ih (h.weaken _ _ hi)

theorem reach (hJ : ∀ i ∈ J, R (k+1) i) (hi : i ∈ nearby G J) : R k i := by
  obtain ⟨j,hj,hij⟩ := mem_biUnion.mp hi
  exact h.step k j i (hJ _ hj) hij

end Buffer

theorem Local.influence (h : Local G W D ε) (h' : Local G W' D ε)
    (he : ε*2^D ≤ 1/256) (hR : Buffer G R) (hw : alike W W' R)
    (hd : Disjoint J S) (ht : ∀ i ∈ J, R k i) :
    ‖share W J S-share W' J S‖ ≤ fade k * bill G ε J S := by
  have hp := h.nonneg
  induction S using Finset.strongInductionOn generalizing J k with
  | _ S ih =>
    cases k with
    | zero =>
      rw [fade,pow_zero,mul_one,two_mul]
      exact (norm_sub_le ..).trans (add_le_add (h.share_price hd) (h'.share_price hd))
    | succ k =>
      by_cases ha : Disjoint (nearby G J) S
      · rw [h.free_share hd ha,h'.free_share hd ha,
          hw J (fun i hi => hR.initial (ht i hi)),sub_self,norm_zero]
        exact mul_nonneg (fade_nonneg _) (by unfold bill; positivity)
      obtain ⟨i,hi,hiS⟩ := not_disjoint_iff.mp ha
      have hq := hR.reach ht hi
      have hd' : Disjoint J (S.erase i) := hd.mono_right (erase_subset ..)
      have hj : i ∉ J := fun h => disjoint_left.mp hd h hiS
      have hg : bill G ε J S = bill G ε J (S.erase i)*2 := by
        have hh : rim G J S = insert i (rim G J (S.erase i)) := by
          rw [← rim_insert hi,insert_erase hiS]
        rw [bill,hh,card_insert_of_notMem (by simp [rim]),pow_succ,bill,mul_assoc]
      have hy := h'.share_price hd
      rw [hg] at hy ⊢
      refine attenuate (d:=share W' {i} (S.erase i)) (u:=share W (insert i J) (S.erase i))
        (v:=share W' (insert i J) (S.erase i)) (by unfold bill; positivity) he ?_ ?_
        (h.share_single (notMem_erase i S)) hy (ih _ (erase_ssubset hiS) hd' ht) ?_ ?_
      · simpa only [insert_erase hiS] using h.share_step (J:=J) (notMem_erase i S)
      · simpa only [insert_erase hiS] using h'.share_step (J:=J) (notMem_erase i S)
      · refine (ih _ (erase_ssubset hiS) (J:=insert i J) (k:=k)
          (disjoint_insert_left.mpr ⟨notMem_erase i S,hd'⟩) ?_).trans
          (mul_le_mul_of_nonneg_left (h.add_price hj _) (fade_nonneg _))
        intro j hj'
        rcases mem_insert.mp hj' with rfl|hm
        · exact hq
        exact hR.weaken _ _ (ht _ hm)
      refine (ih _ (erase_ssubset hiS) (J:={i}) (k:=k) (by simp) (by simpa using hq)).trans
        (mul_le_mul_of_nonneg_left (h.singleton _ _) (fade_nonneg _))

end Knots

end Exciton
