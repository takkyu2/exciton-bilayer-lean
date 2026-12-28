module

public import Exciton.Plateau
public import Exciton.Matching
public import Exciton.Center

/-! Exact matching, reference sector, and dimer counts for both sides of half filling. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
open Weak

namespace Plateau
open Orbital
variable {ι : Type} [DecidableEq ι] [Fintype ι] {p q : ℕ} [NeZero q] {N : ι → ℕ}
    [∀ i, NeZero (N i)]

def starts (a : ι) (p q : ℕ) [NeZero q] (N : ι → ℕ) [∀ i, NeZero (N i)] :=
  (univ : Finset (Box (period a q) N)).filter fun x =>
    (within (period a q) N x a).val < 2 * count p q ∧ (within (period a q) N x a).val % 2 = 0

theorem start_iff (a : ι) (x : Box (period a q) N) :
    x ∈ starts a p q N ↔ strong a p q (within (period a q) N x,a) := by simp [starts,strong]

def pairing (a : ι) (ha : 2*p ≠ q) (N : ι → ℕ) [∀ i, NeZero (N i)] :
    Matching (Box (period a q) N) where
  start := starts a p q N
  next := Equiv.addRight (unit _ a)
  dilute := decide (2*p < q)
  separate x h := by
    change tip (x,a) ∉ starts a p q N
    rw [start_iff,internal_value]
    exact disjoint_next a ha ((start_iff a x).mp h)

theorem within_axis (a : ι) (q : ℕ) [NeZero q] (N : ι → ℕ) [∀ i, NeZero (N i)] :
    Function.Bijective (fun x : Box (period a q) N =>
      (within (period a q) N x a,cell (period a q) N x)) := by
  apply (Fintype.bijective_iff_injective_and_card ..).mpr
  constructor
  · intro x y h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    apply cell_ext h₂
    funext i
    by_cases hi : i = a
    · subst i; exact h₁
    apply ZMod.val_injective
    have hk : period a q i = 1 := by simp [period,hi]
    have hx := (within (period a q) N x i).val_lt
    have hy := (within (period a q) N y i).val_lt
    omega
  · rw [Fintype.card_prod,card_box,card_point,ZMod.card,period_prod,period_axis]

theorem starts_card (a : ι) (ha : 2*p ≠ q) (N : ι → ℕ) [∀ i, NeZero (N i)] :
    (starts a p q N).card = count p q * ∏ i, N i := by
  let Y := Box (period a q) N
  let f : Y → ZMod (period a q a) × Point N := fun x =>
    (within (period a q) N x a,cell (period a q) N x)
  let T := (range (count p q)) ×ˢ (univ : Finset (Point N))
  have he : (starts a p q N).card = T.card := by
    apply card_bij (fun x _ => ((f x).1.val / 2,(f x).2))
    · intro x hx
      have h : (f x).1.val < 2 * count p q := ((start_iff a x).mp hx).2.1
      exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_univ _⟩
    · intro x hx y hy h
      have h₁ : (f x).1.val % 2 = 0 := ((start_iff a x).mp hx).2.2
      have h₂ : (f y).1.val % 2 = 0 := ((start_iff a y).mp hy).2.2
      obtain ⟨hk,hf⟩ := Prod.mk.inj h
      apply (within_axis a q N).1
      exact Prod.ext (ZMod.val_injective _ (show (f x).1.val = (f y).1.val by omega)) hf
    rintro ⟨k,y⟩ hy
    have hk := mem_range.mp (mem_product.mp hy).1
    obtain ⟨x,hx⟩ := (within_axis a q N).2 (↑(2*k),y)
    change f x = _ at hx
    have he : (f x).1.val = 2*k := by
      rw [hx]
      exact ZMod.val_natCast_of_lt (by rw [period_axis]; have := count_lt ha; omega)
    refine ⟨x,(start_iff a x).mpr ⟨rfl,?_,?_⟩,Prod.ext (by simp [he]) (by change (f x).2 = y; rw [hx])⟩
    · change (f x).1.val < _
      omega
    change (f x).1.val % 2 = _
    omega
  rw [he,card_product,card_range,card_univ,card_point]

theorem head_eq (a : ι) (hpq : p < q) (ha : 2*p ≠ q) (N : ι → ℕ) [∀ i, NeZero (N i)] :
    headCount (pairing a ha N).pairs = filling p N := by
  rw [headCount,occupied,Matching.count_formula]
  change (if decide (2*p < q) then (starts a p q N).card
    else Fintype.card (Box (period a q) N) - (starts a p q N).card) = _
  rw [starts_card a ha,card_box,period_prod,← Nat.sub_mul,filling]
  split
  · next h => rw [decide_eq_true_iff] at h; congr 1; unfold count; omega
  next h =>
    rw [decide_eq_true_iff] at h
    congr 1
    unfold count
    omega

end Plateau
end Torus
end Exciton
