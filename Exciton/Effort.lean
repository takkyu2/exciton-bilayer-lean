module

public import Exciton.Balance
public import Exciton.MoveEnd
public import Exciton.Switch

/-! Commutator estimates with the full two-layer generator on ordered one-species operations. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Spread

open Weak
open scoped Kronecker
variable {I : Type} [Fintype I] [DecidableEq I]
    {H : Mat (I × I)} {A B : Mat I} {a b c d : ℝ}

def here (A : Mat I) := cross A 1

omit [Fintype I] in
theorem here_add (A B : Mat I) : here (A+B) = here A + here B := by simp [here,cross,add_kronecker]
omit [Fintype I] in
theorem here_sub (A B : Mat I) : here (A-B) = here A - here B := by ext; simp [here,cross,kroneckerMap_apply,_root_.sub_mul]
theorem here_mul (A B : Mat I) : here (A*B) = here A * here B := by simp [here,cross_mul]
omit [Fintype I] in
theorem here_adj (A : Mat I) : here Aᴴ = (here A)ᴴ := by simp [here,cross_adj]
omit [Fintype I] in
theorem here_one : here (1 : Mat I) = 1 := cross_one

def Effort (H : Mat (I × I)) (A : Mat I) (a b : ℝ) :=
  Bound (here A) a ∧ Bound (bracket H (here A)) b

theorem Effort.add (s : Effort H A a b) (t : Effort H B c d) : Effort H (A+B) (a+c) (b+d) := by
  rw [Effort,here_add,map_add]
  exact ⟨s.1.add t.1,s.2.add t.2⟩

theorem Effort.sub (s : Effort H A a b) (t : Effort H B c d) : Effort H (A-B) (a+c) (b+d) := by
  rw [Effort,here_sub,map_sub]
  exact ⟨s.1.sub t.1,s.2.sub t.2⟩

theorem Effort.mul (s : Effort H A a b) (t : Effort H B c d) :
    Effort H (A*B) (a*c) (b*c+a*d) := by
  rw [Effort,here_mul,bracket_mul]
  exact ⟨s.1.mul t.1,(s.2.mul t.1).add (s.1.mul t.2)⟩

theorem Effort.one (H : Mat (I × I)) : Effort H 1 1 0 := by
  rw [Effort,here_one,bracket_one]
  exact ⟨Bound.one,Bound.zero⟩

theorem Effort.mono (s : Effort H A a b) (h : a ≤ c) (k : b ≤ d) :
    Effort H A c d := ⟨s.1.mono h,s.2.mono k⟩

open Cold
variable {X E : Type} [DecidableEq X] [Fintype X] [Fintype E] {m : ℕ}
    {g : Net X E} {U β r h : ℝ} {D : ℕ}

abbrev joint (g : Net X E) (m : ℕ) (U : ℝ) := scatter (drift g m U 0) (onsite X m) U

def hopCost (a U : ℝ) (D : ℕ) := 8*D*a + 4*U

theorem hop_effort (hs : Sparse g univ D) (hw : ∀ e, |g.amp e| ≤ a) (ha : 0 ≤ a)
    (hu : 0 < U) (m : ℕ) (x y : X) :
    Effort (joint g m U) (O m x y) 1 (hopCost a U D) := by
  classical
  let R := onsite X m
  let A := O m x y
  let T := drift g m U 0
  let f (i) := cross (R i * A) (R i) - cross (A * R i) (R i)
  have hr (i : X) : Bound (R i) 1 := O_bound m i i
  have ht : Bound A 1 := O_bound m x y
  have hf (i) : Bound (f i) 2 := by
    have h₁ := ((hr i).mul ht).cross (hr i) (by norm_num)
    have h₂ := (ht.mul (hr i)).cross (hr i) (by norm_num)
    unfold f; convert h₁.sub h₂ using 1; norm_num
  have he : bracket (joint g m U) (here A) =
      here (bracket T A) + U • ∑ i ∈ ({x,y} : Finset X), f i := by
    have hh : ∑ i, f i = ∑ i ∈ ({x,y} : Finset X), f i := by
      refine (sum_subset (subset_univ _) fun i _ hi => ?_).symm
      rw [mem_insert,mem_singleton,not_or] at hi
      unfold f R A onsite
      rw [commute_ne m hi.1 hi.2,sub_self]
    have hz : cross A 0 = 0 := by ext; simp [cross,kroneckerMap_apply]
    simp only [joint,here,commutator,bracket_one,hz,add_zero,mul_one,one_mul]
    rw [← hh]
  constructor
  · simpa [here] using ht.cross Bound.one zero_le_one
  change Bound (bracket _ (here A)) _
  rw [he]
  unfold hopCost
  apply Bound.add
  · simpa [here,A,T] using (first hs hw ha U m x y).cross Bound.one (by positivity)
  have hc : (({x,y} : Finset X).card:ℝ) ≤ 2 := by exact_mod_cast card_le_two
  refine ((Bound.sum {x,y} (fun i _ => hf i)).real U).mono ?_
  rw [sum_const,nsmul_eq_mul,abs_of_pos hu]
  nlinarith


end Spread

end Exciton
