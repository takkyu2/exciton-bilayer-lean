module

public import Exciton.AllowedStep

/-! Both spin traces are strictly positive at every interior filling. -/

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

set_option maxHeartbeats 800000 in
theorem spun_positive (h : Connected g U) (hs : Alternating g L) (hx : Lᶜ.card < L.card)
    (k : Connected f U) (ks : Alternating f O') (hy : O'ᶜ.card < O'.card)
    (hc : Aligned L O' C δ)
    (hn : C ≠ 0) (hb : 0 < b) (hl : Lᶜ.card + O'ᶜ.card < r) (hr : r < L.card + O'.card) (x : X) (y : Y) :
    0 < spinZ h k L O' C δ 0 b r ∧ 0 < spinNum h k hx hy C δ b r x y := by
  obtain ⟨i,j,hi,hj⟩ := step_at hx hy hl hr
  have ht := spin_kernel h hs hx k ks hy hc hn hb
  have hp := probe_sign h k hx hy x y
  constructor
  · rw [spinZ,totaling,Matrix.trace]
    simp only [Matrix.diag_apply,Matrix.diagonal_mul]
    refine sum_pos' (fun a _ => mul_nonneg (by split <;> simp) (ht a a).1) ⟨i,mem_univ _,?_⟩
    rw [ite_eq_left hi,one_mul]
    exact (ht i i).2 (.inl rfl)
  rw [spinNum,totaling,← Matrix.mul_assoc,Matrix.trace]
  simp only [Matrix.diag_apply,Matrix.mul_diagonal]
  simp only [Matrix.mul_apply]
  have hd (a c : Spins L O') := mul_nonneg (ht a c).1 (hp c a).1
  refine sum_pos' (fun a _ => mul_nonneg (sum_nonneg fun c _ => hd a c)
    (by split <;> simp)) ⟨i,mem_univ _,?_⟩
  rw [ite_eq_left hi,mul_one]
  exact sum_pos' (fun c _ => hd i c) ⟨j,mem_univ _,mul_pos ((ht i j).2 (.inr hj)) ((hp j i).2 hj)⟩


end Virtual

end Exciton
