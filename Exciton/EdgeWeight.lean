module

public import Exciton.Casimir

/-! Positive diagonal vectors in the extreme weight spaces of the staggered spin. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Magnet

open Cold
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B C D K : Mat I} {V : Mat J} {v : J → ℂ} {r : ℝ}
open Spread Weak
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {m : ℕ}
    {g : Net X E} {U e : ℝ} {M : Mat (Fixed X m)} {x y z : X} {a b : Fixed X m}
variable {s t : Finset X} {c : Fixed X (m+1)} {σ : X → ℂ}

variable {L : Finset X}

def cap (L s : Finset X) : ℂ :=
  (Nat.factorial (s ∩ L).card : ℂ) * (Nat.factorial (s ∩ Lᶜ).card : ℂ)

theorem cap_pos (L s : Finset X) : 0 < cap L s := by
  have hp (a : ℕ) : (0:ℂ) < Nat.factorial a := by exact_mod_cast Nat.factorial_pos a
  exact mul_pos (hp _) (hp _)

theorem cap_flip (L s : Finset X) : cap Lᶜ s = cap L s := by
  rw [cap,cap,compl_compl,mul_comm]

theorem cap_drop (hx : x ∈ s) (hl : x ∈ L) :
    ((s ∩ L).card:ℂ) * cap L (s.erase x) = cap L s := by
  have h₁ : s.erase x ∩ L = (s ∩ L).erase x := by ext; simp
  have h₂ : s.erase x ∩ Lᶜ = s ∩ Lᶜ := by
    ext y; by_cases hy : y = x <;> simp [hy,hl]
  have hc := card_erase_add_one (mem_inter.mpr ⟨hx,hl⟩)
  have hf : ((s ∩ L).card : ℂ) * (Nat.factorial ((s ∩ L).erase x).card : ℂ) =
      (Nat.factorial (s ∩ L).card : ℂ) := by
    rw [← hc,Nat.factorial_succ,Nat.cast_mul]
  rw [cap,cap,h₁,h₂,← mul_assoc,hf]

theorem cap_side (h : Lᶜ.card < s.card) : ∑ x ∈ s ∩ L, cap L (s.erase x) = cap L s := by
  have hx : 0 < (s ∩ L).card := by
    by_contra! ht
    apply (not_le.mpr h)
    apply card_le_card
    intro x hxs
    exact mem_compl.mpr (fun hl => (not_lt.mpr ht) (card_pos.mpr ⟨x,mem_inter.mpr ⟨hxs,hl⟩⟩))
  have hz : ((s ∩ L).card:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  apply mul_left_cancel₀ hz
  rw [mul_sum]
  refine (sum_congr rfl (g := fun _ => cap L s) ?_).trans ?_
  · intro x hxl
    exact cap_drop (mem_inter.mp hxl).1 (mem_inter.mp hxl).2
  rw [sum_const,nsmul_eq_mul]

theorem cap_sum (hl : Lᶜ.card < s.card) (hr : L.card < s.card) :
    ∑ x ∈ s, color L x * cap L (s.erase x) = 0 := by
  have ht := cap_side (s := s) (L := Lᶜ) (by simpa using hr)
  simp_rw [cap_flip] at ht
  let f (x : X) := color L x * cap L (s.erase x)
  have h₁ : ∑ x ∈ s ∩ L, f x = cap L s := by
    rw [← cap_side hl]
    exact sum_congr rfl fun x hx => by simp [f,color,(mem_inter.mp hx).2]
  have h₂ : ∑ x ∈ s \ L, f x = -cap L s := by
    rw [sdiff_eq_inter_compl,← ht,← sum_neg_distrib]
    exact sum_congr rfl fun x hx => by simp [f,color,mem_compl.mp (mem_inter.mp hx).2]
  change ∑ x ∈ s, f x = _
  rw [← sum_inter_add_sum_sdiff s L f,h₁,h₂,add_neg_cancel]

theorem cap_up (hl : Lᶜ.card ≤ m) (hr : L.card ≤ m) :
    up m L *ᵥ trial m (cap L) = 0 := by
  rw [up,raise_trial]
  funext ⟨a,b⟩
  have ht := cap_sum (s := a.val) (L := L) (by rw [a.property]; omega) (by rw [a.property]; omega)
  simp [trial,ht]

theorem cap_down (hl : m < Lᶜ.card) (hr : m < L.card) :
    (up m L)ᴴ *ᵥ trial (m+1) (fun s => cap L sᶜ) = 0 := by
  rw [up,lower_trial]
  funext ⟨a,b⟩
  have h₁ := card_add_card_compl a.val
  have h₂ := card_add_card_compl L
  have h₃ := a.property
  have ht := cap_sum (s := a.valᶜ) (L := L) (by omega) (by omega)
  have he (x : X) : (insert x a.val)ᶜ = a.valᶜ.erase x := by ext; simp
  simp [trial,he,ht]

end Magnet

end Exciton
