module

public import Exciton.Trial

/-! Strictly positive factorial weights for the imbalanced spin ladder, with exact raising and lowering recurrences. -/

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

def color (L : Finset X) (x : X) : ℂ := if x ∈ L then 1 else -1

def quota (L s : Finset X) : ℂ :=
  (Nat.factorial (s ∩ L).card : ℂ) * (Nat.factorial (sᶜ ∩ L).card : ℂ)

omit [Fintype X] in
@[simp] theorem color_bar (L : Finset X) (x : X) : conj (color L x) = color L x := by
  unfold color; split <;> simp

theorem quota_pos (L s : Finset X) : 0 < quota L s := by
  have hp (a : ℕ) : (0:ℂ) < Nat.factorial a := by exact_mod_cast Nat.factorial_pos a
  exact mul_pos (hp _) (hp _)

theorem quota_flip (L s : Finset X) : quota L sᶜ = quota L s := by
  rw [quota,quota,compl_compl,mul_comm]

theorem quota_drop (hx : x ∈ s) (hl : x ∈ L) :
    ((s ∩ L).card:ℂ) * quota L (s.erase x) =
      (((sᶜ ∩ L).card:ℂ)+1) * quota L s := by
  have h₁ : s.erase x ∩ L = (s ∩ L).erase x := by ext; simp
  have h₂ : (s.erase x)ᶜ ∩ L = insert x (sᶜ ∩ L) := by
    ext y
    by_cases hy : y = x <;> simp [hy,hx,hl]
  have hc := card_erase_add_one (mem_inter.mpr ⟨hx,hl⟩)
  have hf : ((s ∩ L).card : ℂ) * (Nat.factorial ((s ∩ L).erase x).card : ℂ) =
      (Nat.factorial (s ∩ L).card : ℂ) := by
    rw [← hc,Nat.factorial_succ,Nat.cast_mul]
  rw [quota,quota,h₁,h₂,card_insert_of_notMem (by simp [hx]),Nat.factorial_succ,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,← mul_assoc,hf]
  ring

theorem quota_same (hl : x ∉ L) : quota L (s.erase x) = quota L s := by
  have h₁ : s.erase x ∩ L = s ∩ L := by
    ext y; by_cases hy : y = x <;> simp [hy,hl]
  have h₂ : (s.erase x)ᶜ ∩ L = sᶜ ∩ L := by
    ext y; by_cases hy : y = x <;> simp [hy,hl]
  rw [quota,quota,h₁,h₂]

theorem quota_sum (h : Lᶜ.card < s.card) :
    ∑ x ∈ s, color L x * quota L (s.erase x) =
      ((L.card:ℂ)+1-s.card) * quota L s := by
  have hx : 0 < (s ∩ L).card := by
    by_contra! ht
    apply (not_le.mpr h)
    apply card_le_card
    intro x hxs
    exact mem_compl.mpr (fun hl => (not_lt.mpr ht) (card_pos.mpr ⟨x,mem_inter.mpr ⟨hxs,hl⟩⟩))
  have hz : ((s ∩ L).card:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  let f (x : X) := color L x * quota L (s.erase x)
  have h₁ : ∑ x ∈ s ∩ L, f x = (((sᶜ ∩ L).card:ℂ)+1) * quota L s := by
    apply mul_left_cancel₀ hz
    rw [mul_sum]
    refine (sum_congr rfl (g := fun _ => (((sᶜ ∩ L).card:ℂ)+1) * quota L s) ?_).trans ?_
    · intro x hxl
      obtain ⟨hs,hl⟩ := mem_inter.mp hxl
      unfold f
      rw [color,ite_eq_left hl,one_mul]
      exact quota_drop hs hl
    rw [sum_const,nsmul_eq_mul]
  have h₂ : ∑ x ∈ s \ L, f x = (s \ L).card * (-quota L s) := by
    refine (sum_congr rfl (g := fun _ => -quota L s) ?_).trans ?_
    · intro x hxl
      have hl := (mem_sdiff.mp hxl).2
      simp [f,color,hl,quota_same hl]
    rw [sum_const,nsmul_eq_mul]
  have hh : (s ∩ L).card + (s \ L).card = s.card := card_inter_add_card_sdiff s L
  have hl : (s ∩ L).card + (sᶜ ∩ L).card = L.card := by
    rw [inter_comm s,inter_comm sᶜ,← sdiff_eq_inter_compl]
    exact card_inter_add_card_sdiff L s
  change ∑ x ∈ s, f x = _
  rw [← sum_inter_add_sum_sdiff s L f,h₁,h₂]
  rw [← hh,← hl]
  push_cast
  ring

theorem quota_add (h : s.card < L.card) :
    ∑ x ∈ sᶜ, conj (color L x) * quota L (insert x s) =
      ((s.card:ℂ)+1-Lᶜ.card) * quota L s := by
  have h₁ := card_add_card_compl L
  have h₂ := card_add_card_compl s
  have ht := quota_sum (s := sᶜ) (L := L) (by omega)
  have he (x : X) : quota L (sᶜ.erase x) = quota L (insert x s) := by
    rw [← quota_flip,show (sᶜ.erase x)ᶜ = insert x s by ext; simp]
  simp_rw [color_bar]
  simp_rw [he,quota_flip] at ht
  rw [ht]
  have hn : L.card + Lᶜ.card = s.card + sᶜ.card := h₁.trans h₂.symm
  have hn' : (L.card:ℂ) + Lᶜ.card = s.card + (sᶜ.card:ℂ) := by exact_mod_cast hn
  rw [show (L.card:ℂ)+1-sᶜ.card = (s.card:ℂ)+1-Lᶜ.card by linear_combination hn']

end Magnet

end Exciton
