module

public import Exciton.Weave
public import Exciton.Quota

/-! The strictly positive trial coefficients detect both directions of the adjacent-sector ladder. -/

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

abbrev seed (m : ℕ) (L : Finset X) := trial m (quota L)
abbrev up (m : ℕ) (L : Finset X) := raise m (color L)

def Alternating (g : Net X E) (L : Finset X) :=
  ∀ i, color L (g.dst i) = -color L (g.src i)

theorem seed_up (h : Lᶜ.card ≤ m) :
    up m L *ᵥ seed m L = ((L.card:ℂ) - m) • seed (m+1) L := by
  rw [up,seed,seed,raise_trial]
  funext ⟨a,b⟩
  have ht := quota_sum (s := a.val) (L := L) (by rw [a.property]; omega)
  rw [a.property,Nat.cast_add,Nat.cast_one,show (L.card:ℂ)+1-(m+1) = L.card-(m:ℂ) by ring] at ht
  simp [trial,ht,mul_ite]

theorem seed_down (h : m < L.card) :
    (up m L)ᴴ *ᵥ seed (m+1) L = ((m:ℂ) + 1 - Lᶜ.card) • seed m L := by
  rw [up,seed,seed,lower_trial]
  funext ⟨a,b⟩
  have ht := quota_add (s := a.val) (L := L) (by rwa [a.property])
  rw [a.property] at ht
  simp only [color_bar] at ht
  simp [trial,ht,mul_ite]

theorem seed_positive (hm : m ≤ Fintype.card X) (hc : M.PosDef) (L : Finset X) :
    0 < star (flat M) ⬝ᵥ seed m L := by
  let _ := fixed_nonempty hm
  simp only [dotProduct,Fintype.sum_prod_type,flat,Pi.star_apply,seed,trial,
    mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
  refine sum_pos (fun s _ => ?_) univ_nonempty
  rw [show star (M s s) = M s s from congrArg (fun T : Mat (Fixed X m) => T s s) hc.isHermitian.eq]
  exact mul_pos hc.diag_pos (quota_pos _ _)

omit [DecidableEq I] [DecidableEq J] in
theorem inner_swap {R : Matrix I J ℂ} {u : J → ℂ} {w : I → ℂ} :
    star (R *ᵥ u) ⬝ᵥ w = star u ⬝ᵥ Rᴴ *ᵥ w := by
  rw [star_mulVec,dotProduct_mulVec]

omit [DecidableEq I] [DecidableEq J] in
theorem inner_shift {R : Matrix I J ℂ} {u : J → ℂ} {w : I → ℂ} :
    star (Rᴴ *ᵥ w) ⬝ᵥ u = star w ⬝ᵥ R *ᵥ u := by
  rw [star_mulVec,conjTranspose_conjTranspose,dotProduct_mulVec]

theorem up_live (hl : Lᶜ.card ≤ m) (hr : m < L.card)
    (hc : M.PosDef) : up m L *ᵥ flat M ≠ 0 := by
  have hm : m ≤ Fintype.card X := hr.le.trans (card_le_univ _)
  have hp : (m:ℂ) + 1 - Lᶜ.card ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast (show Lᶜ.card < m+1 by omega)))
  intro hz
  have ht := inner_swap (R := up m L) (u := flat M) (w := seed (m+1) L)
  rw [hz,star_zero,zero_dotProduct,seed_down hr,dotProduct_smul,smul_eq_mul] at ht
  exact mul_ne_zero hp (seed_positive hm hc L).ne' ht.symm

theorem down_live (hl : Lᶜ.card ≤ m) (hr : m < L.card)
    {M : Mat (Fixed X (m+1))} (hc : M.PosDef) :
    (up m L)ᴴ *ᵥ flat M ≠ 0 := by
  have hm : m+1 ≤ Fintype.card X := hr.trans_le (card_le_univ _)
  have hp : (L.card:ℂ) - m ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast hr))
  intro hz
  have ht := inner_shift (R := up m L) (u := seed m L) (w := flat M)
  rw [hz,star_zero,zero_dotProduct,seed_up hl,dotProduct_smul,smul_eq_mul] at ht
  exact mul_ne_zero hp (seed_positive hm hc L).ne' ht.symm

end Magnet

end Exciton
