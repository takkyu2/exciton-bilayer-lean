module

public import Exciton.EdgeWeight

/-! An extremal trial vector with positive overlap detects the exact end of the ground-state ladder. -/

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

theorem trial_positive (hm : m ≤ Fintype.card X) (hc : M.PosDef)
    {f : Finset X → ℂ} (hf : ∀ s, 0 < f s) :
    0 < star (flat M) ⬝ᵥ trial m f := by
  let _ := fixed_nonempty hm
  simp only [dotProduct,Fintype.sum_prod_type,flat,Pi.star_apply,trial,
    mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
  refine sum_pos (fun s _ => ?_) univ_nonempty
  rw [show star (M s s) = M s s from congrArg (fun T : Mat (Fixed X m) => T s s) hc.isHermitian.eq]
  exact mul_pos hc.diag_pos (hf _)

omit [DecidableEq J] in
theorem null_through (h : Connected g U) (hm : m ≤ Fintype.card X)
    {W : Matrix J (Sector X m) ℂ} (hv : V.IsHermitian)
    (ht : Through W V (H g m U 0 0))
    {f : Finset X → ℂ} (hf : ∀ s, 0 < f s) (hz : W *ᵥ trial m f = 0)
    {w : Sector X m → ℂ}
    (he : H g m U 0 0 *ᵥ w = groundEnergy g m U 0 0 • w) : W *ᵥ w = 0 := by
  obtain ⟨M,hc,hM,ha,_⟩ := h.ground hm
  have hn : M ≠ 0 := by intro e; simp [e] at hM
  obtain ⟨z,rfl⟩ := same_ground h hm ha hn he
  have hW := through_vec (through_adjoint ht hv (H_hermitian ..)) (through_vec ht ha)
  obtain ⟨u,hu⟩ := same_ground h hm ha hn hW
  have hi := inner_shift (R := W) (w := W *ᵥ flat M) (u := trial m f)
  rw [hu,star_smul,smul_dotProduct,smul_eq_mul,hz,dotProduct_zero] at hi
  have hi' := (mul_eq_zero.mp hi).resolve_right (trial_positive hm hc hf).ne'
  rw [star_eq_zero.mp hi',zero_smul] at hu
  have hx : W *ᵥ flat M = 0 := dotProduct_star_self_eq_zero.mp (by rw [inner_swap,hu,dotProduct_zero])
  rw [mulVec_smul,hx,smul_zero]

theorem top_weight (h : Connected g U) (hs : Alternating g L)
    (hl : Lᶜ.card ≤ m) (hr : L.card ≤ m) (hm : m ≤ Fintype.card X)
    {w : Sector X m → ℂ}
    (he : H g m U 0 0 *ᵥ w = groundEnergy g m U 0 0 • w) :
    up m L *ᵥ w = 0 :=
  null_through h hm (H_hermitian ..) (raise_intertwines h.proper hs m U)
    (cap_pos L) (cap_up hl hr) he

theorem bottom_weight (h : Connected g U) (hs : Alternating g L)
    (hl : m < Lᶜ.card) (hr : m < L.card)
    {w : Sector X (m+1) → ℂ}
    (he : H g (m+1) U 0 0 *ᵥ w = groundEnergy g (m+1) U 0 0 • w) :
    (up m L)ᴴ *ᵥ w = 0 :=
  null_through h (hr.trans_le (card_le_univ _)) (H_hermitian ..)
    (through_adjoint (raise_intertwines h.proper hs m U) (H_hermitian ..) (H_hermitian ..))
    (fun s => cap_pos L sᶜ) (cap_down hl hr) he

end Magnet

end Exciton
