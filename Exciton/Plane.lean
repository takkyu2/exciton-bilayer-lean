module

public import Exciton.Duality

/-! Periodic rectangles. Cut counting adapts quantum_bkt/QXY/Geometry and Shell
(Kou Misaki, Apache-2.0) to unequal lengths and one orientation per edge. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Plane
abbrev Site (L M : ℕ) := ZMod L × ZMod M
abbrev Edge (L M : ℕ) := Site L M × Bool
variable {L M : ℕ} [NeZero L] [NeZero M]

def step (i : Bool) : Site L M := if i then (0,1) else (1,0)
def tip (e : Edge L M) := e.1 + step e.2
def grid (w : Edge L M → ℝ) : Net (Site L M) (Edge L M) := ⟨tip,Prod.fst,w⟩
def rad (z : ZMod L) := min z.val (L-z.val)
def radius (x : Site L M) := max (rad x.1) (rad x.2)
def dist (x y : Site L M) := rad (y.1 - x.1) + rad (y.2 - x.2)

theorem card_site (L M : ℕ) [NeZero L] [NeZero M] :
    Fintype.card (Site L M) = L*M := by simp [Site,ZMod.card]

omit [NeZero L] [NeZero M] in
theorem proper (hL : 3 ≤ L) (hM : 3 ≤ M) (w : Edge L M → ℝ) : Proper (grid w) := by
  rintro ⟨x,b⟩
  change x + step b ≠ x
  intro he
  have h := add_left_cancel (he.trans (add_zero x).symm)
  cases b
  · have h₀ : (1 : ZMod L) = 0 := congrArg Prod.fst h
    rw [ZMod.one_eq_zero_iff] at h₀
    omega
  · have h₀ : (1 : ZMod M) = 0 := congrArg Prod.snd h
    rw [ZMod.one_eq_zero_iff] at h₀
    omega

theorem plus_one_val (z : ZMod L) : (z + 1).val = if z.val + 1 = L then 0 else z.val + 1 := by
  have hz := z.val_lt
  by_cases hL : L = 1
  · subst L
    have := (z+1).val_lt
    split <;> omega
  rw [ZMod.val_add,ZMod.val_one'' hL]
  split
  · next h => rw [h,Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem rad_step (z : ZMod L) :
    rad (z + 1) ≤ rad z + 1 ∧ rad z ≤ rad (z + 1) + 1 := by
  have := z.val_lt
  unfold rad
  rw [plus_one_val]
  split <;> omega

omit [NeZero L] [NeZero M] in
@[simp] theorem radius_zero : radius (0 : Site L M) = 0 := by simp [radius,rad]

theorem radius_step (x : Site L M) (i : Bool) :
    radius (x + step i) ≤ radius x + 1 ∧ radius x ≤ radius (x + step i) + 1 := by
  have h := rad_step x.1
  have k := rad_step x.2
  cases i <;> simp only [radius, step, Bool.false_eq_true, ite_false, ite_true, Prod.fst_add,
    Prod.snd_add, add_zero] <;> omega

def band (L : ℕ) [NeZero L] (k : ℕ) : Finset (ZMod L) := univ.filter (fun z => rad z ≤ k)

theorem band_card (L : ℕ) [NeZero L] (k : ℕ) : (band L k).card ≤ 2*k+1 := by
  let f : Fin (k+1) ⊕ Fin k → ZMod L :=
    Sum.elim (fun i => (i.val : ZMod L)) (fun i => ((L - i.val - 1 : ℕ) : ZMod L))
  have h : band L k ⊆ univ.image f := by
    intro z hz
    have h := (mem_filter.mp hz).2
    unfold rad at h
    by_cases ha : z.val ≤ k
    · exact mem_image.mpr ⟨.inl ⟨z.val, by omega⟩, mem_univ _, ZMod.natCast_zmod_val z⟩
    · have := z.val_lt
      refine mem_image.mpr ⟨.inr ⟨L - z.val - 1, by omega⟩, mem_univ _, ?_⟩
      change ((L - (L - z.val - 1) - 1 : ℕ) : ZMod L) = z
      rw [show L - (L - z.val - 1) - 1 = z.val by omega, ZMod.natCast_zmod_val]
  refine ((card_le_card h).trans card_image_le).trans ?_
  rw [card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

def ball (L M : ℕ) [NeZero L] [NeZero M] (k : ℕ) : Finset (Site L M) := univ.filter (fun x => radius x ≤ k)

theorem ball_card (L M : ℕ) [NeZero L] [NeZero M] (k : ℕ) : (ball L M k).card ≤ (2*k+1)^2 := by
  have h : ball L M k ⊆ band L k ×ˢ band M k := by
    intro x hx
    have hh := max_le_iff.mp (mem_filter.mp hx).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hh.1⟩, mem_filter.mpr ⟨mem_univ _, hh.2⟩⟩
  refine (card_le_card h).trans ?_
  rw [card_product, sq]
  exact Nat.mul_le_mul (band_card L k) (band_card M k)

def cuts (k r s : ℕ) : Prop := (r ≤ k ∧ k < s) ∨ (s ≤ k ∧ k < r)

theorem cut_swap (k r s : ℕ) : cuts k r s ↔ cuts k s r := or_comm

theorem cut_base (k t : ℕ) (z : ZMod L)
    (h : cuts k (max (rad z) t) (max (rad (z+1)) t)) :
    (z.val = k ∨ z.val = L - k - 1) ∧ t ≤ k := by
  have := z.val_lt
  unfold cuts rad at h
  rw [plus_one_val] at h
  split at h <;> omega

def rim (L : ℕ) [NeZero L] (k : ℕ) : Finset (ZMod L) := {(k : ZMod L), ((L - k - 1 : ℕ) : ZMod L)}

theorem rim_card (L : ℕ) [NeZero L] (k : ℕ) : (rim L k).card ≤ 2 := by
  unfold rim
  exact (card_insert_le ..).trans (by simp)

theorem rim_band (k t : ℕ) (z : ZMod L)
    (h : cuts k (max (rad z) t) (max (rad (z+1)) t)) :
    z ∈ rim L k ∧ t ≤ k := by
  obtain ⟨ha,hb⟩ := cut_base k t z h
  refine ⟨?_,hb⟩
  rcases ha with ha | ha
  · exact mem_insert.mpr (Or.inl (by rw [← ha, ZMod.natCast_zmod_val]))
  · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (by rw [← ha, ZMod.natCast_zmod_val])))


open Classical
def boundary (L M : ℕ) [NeZero L] [NeZero M] (k : ℕ) : Finset (Edge L M) :=
  univ.filter fun e => cuts k (radius e.1) (radius (tip e))

theorem boundary_card (L M : ℕ) [NeZero L] [NeZero M] (k : ℕ) :
    (boundary L M k).card ≤ 4 * (2*k+1) := by
  let h := (rim L k ×ˢ band M k).image (fun x => (x,false))
  let v := (band L k ×ˢ rim M k).image (fun x => (x,true))
  have ha : boundary L M k ⊆ h ∪ v := by
    rintro ⟨⟨x,y⟩,b⟩ he
    have hc : cuts k (radius (x,y)) (radius ((x,y) + step b)) := (mem_filter.mp he).2
    cases b
    · simp only [step, Bool.false_eq_true, ite_false, radius, Prod.fst_add, Prod.snd_add,
        add_zero] at hc
      obtain ⟨h₁,h₂⟩ := rim_band k (rad y) x hc
      exact mem_union.mpr (Or.inl (mem_image.mpr ⟨(x,y),mem_product.mpr
        ⟨h₁,mem_filter.mpr ⟨mem_univ _,h₂⟩⟩,rfl⟩))
    · simp only [step, ite_true, radius, Prod.fst_add, Prod.snd_add, add_zero] at hc
      rw [max_comm (rad x), max_comm (rad x)] at hc
      obtain ⟨h₁,h₂⟩ := rim_band k (rad x) y hc
      exact mem_union.mpr (Or.inr (mem_image.mpr ⟨(x,y),mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,h₂⟩,h₁⟩,rfl⟩))
  refine ((card_le_card ha).trans (card_union_le ..)).trans ?_
  unfold h v
  refine (Nat.add_le_add card_image_le card_image_le).trans ?_
  rw [card_product,card_product]
  exact (Nat.add_le_add (Nat.mul_le_mul (rim_card L k) (band_card M k))
    (Nat.mul_le_mul (band_card L k) (rim_card M k))).trans_eq (by ring)

end Plane
end Exciton
