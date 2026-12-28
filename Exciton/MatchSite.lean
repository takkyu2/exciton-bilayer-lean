module

public import Exciton.MatchDark

/-! Select a physical pair from the block average at a specified displacement. -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
variable {K ρ : ι → ℝ} {ε : ℝ} {L : ℕ} {W : (Point N → ℝ) → ℝ}

open Plateau
variable {p q j n l : ℕ} [NeZero q] {a : ι}
variable {U v ω δ B c tol b β : ℝ}

omit [∀ i, NeZero (N i)] in
theorem displace (a : ι) (hj : 0 < j) (h : 2*j ≤ N a) :
    ∃ u : Point N, 0 ≠ u ∧ distance 0 u = j := by
  let u : Point N := Pi.single a (j : ZMod (N a))
  have he : distance 0 u = j := by
    rw [distance,sum_eq_single a]
    · simp only [Pi.zero_apply,sub_zero,u,Pi.single_eq_same,Plane.rad,
        ZMod.val_natCast_of_lt (show j < N a by omega)]
      omega
    · intro i _ hi
      simp [u,Pi.single_eq_of_ne hi,Plane.rad]
    · simp
  refine ⟨u,?_,he⟩
  intro hn
  rw [← hn] at he
  simp [distance,Plane.rad] at he
  omega

theorem select_pair (a : ι) (hj : 0 < j) (h : 2*j ≤ N a)
    {w : Bond P N → ℝ} {m : ℕ} {x : Point N → Fin n → Box P N}
    {κ : ℝ} {σ : Fin n → ℝ} (hn : 0 < n)
    (hx : ∀ o, Function.Injective (x o) ∧ ∀ k, cell P N (x o k) = o)
    (ht : Visible w m U β κ c tol j L K x σ) :
    ∃ i t, j ≤ distance i t ∧ c ≤ (G (grid w) m U β 0 i t).re := by
  obtain ⟨u,hu,he⟩ := displace a hj h
  let f (z : Fin n × Fin n) := (G (grid w) m U β 0 (x 0 z.1) (x u z.2)).re
  obtain ⟨⟨i,t⟩,_,hmax⟩ := exists_max_image univ f
    ⟨(⟨0,hn⟩,⟨0,hn⟩),mem_univ _⟩
  refine ⟨x 0 i,x u t,le_trans ?_ (Spread.cell_le (x 0 i) (x u t)),?_⟩
  · rw [(hx _).2,(hx _).2,he]
  refine le_of_mul_le_mul_right ((ht.1 0 u hu he.le).trans ?_) (by positivity)
  refine (sum_le_sum (s:=univ) fun k _ => sum_le_sum (s:=univ) fun m _ =>
    hmax (k,m) (mem_univ _)).trans_eq ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  change _ = f (i,t) * _
  ring


end Torus

end Exciton
