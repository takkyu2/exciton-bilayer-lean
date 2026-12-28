module

public import Exciton.OneWindow
public import Exciton.TransferGap

/-! Commensurate tori and the identical exact rational counts for two different hopping motifs. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Tile

open Torus Torus.Plateau Cold
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {p q : ℕ} [NeZero q] {U h : ℝ}

def width (ι : Type) (q : ℕ) (_ : ι) := 4*q

instance width_ne (ι : Type) (q : ℕ) [NeZero q] (i : ι) : NeZero (width ι q i) := by
  unfold width
  infer_instance

def counts (a : ι) (q : ℕ) (N : ι → ℕ) (i : ι) :=
  if i = a then 2*N i else 4*q*N i

instance counts_ne (a : ι) (q : ℕ) [NeZero q] (N : ι → ℕ) [∀ i, NeZero (N i)]
    (i : ι) : NeZero (counts a q N i) := by
  unfold counts
  split <;> infer_instance

omit [Fintype ι] [NeZero q] in
theorem same_sides (a : ι) (q : ℕ) (N : ι → ℕ) (i : ι) :
    period a q i * counts a q N i = width ι q i * N i := by
  unfold period counts width
  split <;> ring

theorem same_volume (a : ι) (q : ℕ) [NeZero q] (N : ι → ℕ) [∀ i, NeZero (N i)] :
    Fintype.card (Box (period a q) (counts a q N)) = Fintype.card (Box (width ι q) N) := by
  simp only [Box,card_point,same_sides a q N]

omit [Fintype ι] [∀ i, NeZero (N i)] in
theorem enlarge (a : ι) (q : ℕ) [NeZero q] (hN : ∀ i, 3 ≤ N i) (i : ι) :
    3 ≤ counts a q N i := by
  have := NeZero.pos q
  unfold counts
  split <;> exact (hN i).trans (Nat.le_mul_of_pos_left _ (by positivity))

omit [DecidableEq ι] [Fintype ι] in
theorem size_min (q : ℕ) [NeZero q] (i : ι) : 3 ≤ width ι q i := by
  unfold width
  have := NeZero.pos q
  omega

theorem volume_min (a : ι) (q : ℕ) [NeZero q] :
    4*q ≤ Fintype.card (Point (width ι q)) := by
  rw [card_point]
  change width ι q a ≤ _
  rw [← mul_prod_erase _ _ (mem_univ a)]
  exact Nat.le_mul_of_pos_right _ (prod_pos fun _ _ => NeZero.pos _)

def depth (q : ℕ) := 1 / (2*(q:ℝ))

theorem depth_pos (q : ℕ) [NeZero q] : 0 < depth q := by
  have := NeZero.pos q
  unfold depth
  positivity

theorem sufficient (a : ι) (q : ℕ) [NeZero q] :
    1 < depth q * Fintype.card (Point (width ι q)) := by
  have := NeZero.pos q
  have hs : 4*(q:ℝ) ≤ Fintype.card (Point (width ι q)) := by exact_mod_cast volume_min a q
  rw [depth,div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
  linarith [show 0 < (q:ℝ) by positivity]



theorem interior_three {V m : ℕ} (hv : 4*q ≤ V)
    (hp : 0 < p) (hpq : p < q) (he : m*q = V*p) :
    0 < m ∧ Interior (depth q) V m ∧
      Interior (depth q) V (m-1) ∧ Interior (depth q) V (m+1) := by
  have := NeZero.pos q
  have hq : 0 < (q:ℝ) := by positivity
  have hl := Nat.le_mul_of_pos_right V hp
  have hr := Nat.mul_le_mul_left V (show p+1 ≤ q from hpq)
  rw [Nat.mul_add,Nat.mul_one] at hr
  have hl' : (V:ℝ) ≤ m*q := by exact_mod_cast hl.trans_eq he.symm
  have hr' : (m:ℝ)*q+V ≤ V*q := by rw [← he] at hr; exact_mod_cast hr
  have hv' : 4*(q:ℝ) ≤ V := by exact_mod_cast hv
  have hm : 0 < m := by by_contra! hf; rw [show m = 0 by omega] at hl'; simp at hl'; omega
  refine ⟨hm,?_,?_,?_⟩ <;>
    simp only [Interior,depth,Nat.cast_add,Nat.cast_one,Nat.cast_sub hm] <;>
    constructor <;> field_simp <;> linarith

end Tile

end Exciton
