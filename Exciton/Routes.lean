module

public import Exciton.Walk
public import Exciton.Perimeter

/-! Bounded graph paths to any site in a cell or an adjacent cell, also across the torus seam. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Spread

open Torus
variable {ι : Type} [DecidableEq ι] {S P N : ι → ℕ}

theorem units (w : Edge S → ℝ) (x : Point S) (i : ι) (k : ℕ) :
    Walk (grid w) k x (x+k • Torus.unit S i) := by
  induction k generalizing x with
  | zero => simpa using Walk.stay (g := grid w) 0 x
  | succ k ih =>
    rw [succ_nsmul,add_comm (k • _),← add_assoc]
    exact .step ⟨(x,i),Or.inl ⟨rfl,rfl⟩⟩ (ih (x+Torus.unit S i))

theorem shifts (w : Edge S → ℝ) (x : Point S) (offset : ι → ℕ) (s : Finset ι) :
    Walk (grid w) (∑ i ∈ s, offset i) x (x+∑ i ∈ s, offset i • Torus.unit S i) := by
  induction s using Finset.induction_on generalizing x with
  | empty => simpa using Walk.stay (g := grid w) 0 x
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,← add_assoc]
    exact (units w x i _).join (ih _)

variable [Fintype ι]

theorem forward (w : Edge S → ℝ) (x : Point S) (offset : ι → ℕ) :
    Walk (grid w) (∑ i, offset i) x (fun i => x i + ↑(offset i)) := by
  have h := shifts w x offset univ
  convert h using 1
  funext j
  rw [Pi.add_apply,Finset.sum_apply,Finset.sum_eq_single j]
  · simp [Torus.unit]
  · intro i _ hn
    simp [Torus.unit,Pi.single_eq_of_ne (Ne.symm hn)]
  simp

variable [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]

def base (P : ι → ℕ) (z : Point N) : Box P N := fun i => ↑(P i * (z i).val)

theorem to_site (w : Bond P N → ℝ) (x : Box P N) :
    Walk (grid w) (∑ i, P i) (base P (cell P N x)) x := by
  have he : (fun i => base P (cell P N x) i + ↑(within P N x i).val) = x := by
    funext i
    rw [base,cell_val,within_val,← Nat.cast_add,add_comm,Nat.mod_add_div,ZMod.natCast_zmod_val]
  have ht := forward w (base P (cell P N x)) (fun i => (within P N x i).val)
  rw [he] at ht
  exact ht.mono (sum_le_sum fun i _ => (within P N x i).val_lt.le)

omit [∀ i, NeZero (P i)] in
theorem base_step (w : Bond P N → ℝ) (z : Point N) (i : ι) :
    Walk (grid w) (∑ j, P j) (base P z) (base P (tip (z,i))) := by
  have he : base P z + P i • Torus.unit (fun j => P j * N j) i = base P (tip (z,i)) := by
    funext j
    by_cases h : j = i
    · subst j
      simp only [base,Pi.add_apply,Pi.smul_apply,Torus.unit,Pi.single_eq_same,tip_dir]
      rw [nsmul_eq_mul,mul_one,← Nat.cast_add,← Nat.mul_succ,Plane.plus_one_val]
      split
      · next h => rw [Nat.succ_eq_add_one,h,ZMod.natCast_self,mul_zero,Nat.cast_zero]
      rfl
    simp [base,Torus.unit,tip_ne z h,Pi.single_eq_of_ne h]
  have ht := units w (base P z) i (P i)
  rw [he] at ht
  exact ht.mono (single_le_sum (f := P) (fun _ _ => Nat.zero_le _) (mem_univ i))

theorem inside (w : Bond P N → ℝ) {x y : Box P N} (he : cell P N x = cell P N y) :
    Walk (grid w) (2 * ∑ i, P i) x y := by
  have ht := (to_site w x).rev
  rw [he] at ht
  rw [two_mul]
  exact ht.join (to_site w y)

theorem beyond (w : Bond P N → ℝ) {x y : Box P N} (i : ι)
    (he : tip (cell P N x,i) = cell P N y) :
    Walk (grid w) (3 * ∑ j, P j) x y := by
  have ht := (to_site w x).rev.join (base_step w _ i)
  rw [he] at ht
  exact (ht.join (to_site w y)).mono (by omega)


end Spread

end Exciton
