module

public import Exciton.Routes

/-! Exact metric of the full graph, and comparison of physical and cell distances. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Spread

open Torus
variable {ι : Type} [DecidableEq ι] {S : ι → ℕ} [∀ i, NeZero (S i)]
    {P N : ι → ℕ} [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]

omit [∀ i, NeZero (S i)] in
theorem move_unit (x : Point S) (i : ι) (k : ℕ) :
    x + k • Torus.unit S i = x + Pi.single i (↑k : ZMod (S i)) := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [Pi.add_apply,Pi.smul_apply,Torus.unit,Pi.single_eq_same]
    rw [nsmul_eq_mul,mul_one]
  simp [Torus.unit,Pi.single_eq_of_ne h]

theorem walk_one (w : Edge S → ℝ) (x : Point S) (i : ι) (z : ZMod (S i)) :
    Walk (grid w) (Plane.rad z) x (x + Pi.single i z) := by
  unfold Plane.rad
  rcases le_total z.val (S i - z.val) with ht|ht
  · rw [min_eq_left ht]
    simpa only [move_unit,ZMod.natCast_zmod_val] using units w x i z.val
  rw [min_eq_right ht]
  have hw := (units w (x + Pi.single i z) i (S i - z.val)).rev
  rw [move_unit,Nat.cast_sub z.val_lt.le,ZMod.natCast_self,ZMod.natCast_zmod_val,
    zero_sub,Pi.single_neg,add_neg_cancel_right] at hw
  exact hw

theorem walk_singles (w : Edge S → ℝ) (x z : Point S) (s : Finset ι) :
    Walk (grid w) (∑ i ∈ s, Plane.rad (z i)) x (x+∑ i ∈ s, Pi.single i (z i)) := by
  induction s using Finset.induction_on generalizing x with
  | empty => simpa using Walk.stay (g := grid w) 0 x
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,← add_assoc]
    exact (walk_one w x i _).join (ih _)

variable [Fintype ι]

theorem shortest (w : Edge S → ℝ) (x y : Point S) :
    Walk (grid w) (distance x y) x y := by
  have ht := walk_singles w x (y-x) univ
  have he : ∑ i, Pi.single i ((y-x) i) = y-x := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · exact fun _ _ hn => Pi.single_eq_of_ne (Ne.symm hn) _
    simp
  rwa [he,add_sub_cancel] at ht

variable {X E : Type} {g : Net X E} {x y : X} {k : ℕ}

theorem Walk.lip (h : Walk g k x y) (f : X → ℕ)
    (hf : ∀ e, f (g.dst e) ≤ f (g.src e) + 1 ∧ f (g.src e) ≤ f (g.dst e) + 1) :
    f y ≤ f x + k := by
  induction h with
  | stay => omega
  | step he _ ih =>
    obtain ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := he <;> have := hf e <;> omega

theorem cell_le (x y : Box P N) :
    distance (cell P N x) (cell P N y) ≤ distance x y := by
  have h := shortest (fun _ => 0) x y
  have ht := h.lip (fun z => distance (cell P N x) (cell P N z)) (by
    rintro ⟨z,i⟩
    simp only [grid,cell_tip]
    split
    · exact distance_step ..
    exact ⟨by omega, by omega⟩)
  simpa only [distance_same,zero_add] using ht


variable {w : Bond P N → ℝ} {z t : Point N}

omit [∀ i, NeZero (P i)] in
theorem base_lift (w : Bond P N → ℝ) (h : Walk (grid (fun _ => 0)) k z t) :
    Walk (grid w) (k * ∑ i, P i) (base P z) (base P t) := by
  induction h with
  | stay => exact .stay ..
  | step he _ ih =>
    rw [Nat.succ_mul,add_comm]
    refine Walk.join ?_ ih
    obtain ⟨⟨v,i⟩,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := he
    · exact base_step w v i
    exact (base_step w v i).rev

theorem physical_le (x y : Box P N) :
    distance x y ≤ (distance (cell P N x) (cell P N y) + 2) * ∑ i, P i := by
  let w : Bond P N → ℝ := fun _ => 0
  have h := base_lift w (shortest (fun _ => 0) (cell P N x) (cell P N y))
  have ht := ((to_site w x).rev.join h).join (to_site w y)
  have hr := ht.lip (distance x) (fun ⟨v,i⟩ => distance_step _ v i)
  rw [distance_same,zero_add] at hr
  exact hr.trans_eq (by ring)

end Spread

end Exciton
