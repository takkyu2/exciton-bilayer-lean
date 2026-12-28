module

public import Exciton.FanFiber

/-! Upper bound on the count of ordinary sites, even when an arm branches. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Grove

open Fermi Cold Weak Magnet Virtual
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {A : Type} [Fintype A] [DecidableEq A]
    {t U a b : ℝ} {s r : ℕ} [NeZero s] [NeZero r]

namespace Fan
variable (D : Fan A) {i j : A} {k : Fin (len s r)} {l : Fin (2*r)}
variable {z : Option (Bud A r)}

omit [Fintype A] in
theorem fiber_bound (z : Option (Bud A r)) (i : A) :
    (D.fiber s z i).card ≤ s + (if z.map Prod.fst = some i then s else 0) := by
  by_cases h : z.map Prod.fst = some i
  · rcases z with _|⟨j,l⟩
    · contradiction
    have hj : j = i := Option.some.inj h
    subst j
    rw [ite_eq_left h,← two_mul,← card_range (2*s)]
    apply card_le_card_of_injOn (fun k => k.val+1 - start s l.val)
    · intro k hk
      have hm := D.inside hk
      unfold InBlock at hm
      exact mem_range.mpr (by simp only; omega)
    intro k hk j hj hh
    have h₁ := D.inside hk
    have h₂ := D.inside hj
    unfold InBlock at h₁ h₂
    simp only at hh
    exact Fin.ext (by omega)
  rw [ite_eq_right h,add_zero]
  apply le_trans _ (card_range s).le
  apply card_le_card_of_injOn Fin.val
  · intro k hk
    have hm := D.outside h hk
    exact mem_range.mpr (by omega)
  exact fun _ _ _ _ he => Fin.ext he

theorem sites_upper (z : Option (Bud A r)) (hc : Fintype.card A ≤ 6) :
    ((D.blocks s r).sites z).card ≤ 1+7*s := by
  rw [D.site_count]
  have hh := sum_le_sum (s:=univ) (fun i _ => D.fiber_bound (s:=s) z i)
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul] at hh
  have h := Nat.mul_le_mul_right s hc
  rcases z with _|⟨j,l⟩ <;> simp at hh ⊢ <;> omega

end Fan

end Grove

end Exciton
