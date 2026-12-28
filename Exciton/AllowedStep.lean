module

public import Exciton.SpinSign

/-! Every interior canonical sector contains an allowed transfer. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y E R : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype E] [Fintype R] {g : Net X E} {f : Net Y R}
    {m n : ℕ} {U : ℝ} {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}
variable {V : Major X Y} {δ β b t θ : ℝ} {r : ℕ}

theorem step_at (hx : Lᶜ.card < L.card) (hy : O'ᶜ.card < O'.card)
    (hl : Lᶜ.card + O'ᶜ.card < r) (hr : r < L.card + O'.card) :
    ∃ i j : Spins L O', i.1.val + i.2.val = r ∧ step j i := by
  let m := max Lᶜ.card (r-O'.card)
  let n := r - (m+1)
  have hm : Lᶜ.card ≤ m ∧ m < L.card := by dsimp [m]; omega
  have hn : O'ᶜ.card ≤ n ∧ n < O'.card := by dsimp [n,m]; omega
  refine ⟨(⟨m,mem_Icc.mpr ⟨hm.1,hm.2.le⟩⟩, ⟨n+1,mem_Icc.mpr ⟨by omega,hn.2⟩⟩),
    (⟨m+1,mem_Icc.mpr ⟨by omega,hm.2⟩⟩, ⟨n,mem_Icc.mpr ⟨hn.1,hn.2.le⟩⟩),?_,rfl,rfl⟩
  dsimp [n,m]
  omega

omit [DecidableEq X] [DecidableEq Y] in
theorem within (hr : r < L.card + O'.card) : r ≤ Fintype.card (X ⊕ Y) := by
  rw [Fintype.card_sum]
  exact hr.le.trans (Nat.add_le_add (card_le_univ _) (card_le_univ _))

theorem spin_kernel (h : Connected g U) (hs : Alternating g L) (hx : Lᶜ.card < L.card)
    (k : Connected f U) (ks : Alternating f O') (hy : O'ᶜ.card < O'.card)
    (hc : Aligned L O' C δ) (hn : C ≠ 0) (hb : 0 < b) (i j : Spins L O') :
    0 ≤ exp ((-b) • phasedLaw h k L O' C δ (phase 0)) i j ∧
      (i = j ∨ step j i → 0 < exp ((-b) • phasedLaw h k L O' C δ (phase 0)) i j) := by
  simp only [phasedLaw,phase,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_pow,inv_one,
    sub_self,zero_smul,add_zero]
  have hp : 0 < (b:ℂ) := by exact_mod_cast hb
  have hg : ((-b) • law h k L O' C δ).IsHermitian :=
    (spin_adjoint h hs k ks hc).smul (by simp [IsSelfAdjoint])
  have ht := entry_heat hg (fun a d he => by
    rw [← Complex.coe_smul,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_neg,neg_mul,← mul_neg]
    exact mul_nonneg hp.le (spin_sign h k hx hy hn δ a d he).1) i j
  refine ⟨ht.1,fun hij => ht.2 (hij.imp_right (fun he => ?_))⟩
  rw [← Complex.coe_smul,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_neg,neg_mul,← mul_neg]
  exact mul_pos hp ((spin_sign h k hx hy hn δ i j (step_ne he).symm).2 he)


end Virtual

end Exciton
