module

public import Exciton.Ladder

/-! Exact staggered raising and lowering norms on the entire canonical ground space. -/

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

variable {Y : Mat (Sector X m)} {μ : ℂ}

omit [DecidableEq I] [DecidableEq J] in
theorem returning {W : Matrix I J ℂ} (h : Through W A V)
    (ha : A.IsHermitian) (hv : V.IsHermitian) : Through (W * Wᴴ) A A := by
  rw [Through,← Matrix.mul_assoc,h,Matrix.mul_assoc,through_adjoint h ha hv,← Matrix.mul_assoc]

theorem acts_on_ground (h : Connected g U) (hm : m ≤ Fintype.card X)
    (hw : Y.IsHermitian) (ht : Through Y (H g m U 0 0) (H g m U 0 0))
    (L : Finset X) (hz : Y *ᵥ seed m L = μ • seed m L)
    (w : Sector X m → ℂ)
    (he : H g m U 0 0 *ᵥ w = groundEnergy g m U 0 0 • w) : Y *ᵥ w = μ • w := by
  obtain ⟨M,hc,hM,ha,_⟩ := h.ground hm
  obtain ⟨z,rfl⟩ := same_ground h hm ha (by intro e; simp [e] at hM) he
  rw [mulVec_smul,eigen_norm h hm hc ha hw ht L hz,smul_comm]

theorem casimir (h : Connected g U) (hs : Alternating g L)
    (hl : Lᶜ.card ≤ m) (hr : m < L.card)
    (w : Sector X (m+1) → ℂ)
    (he : H g (m+1) U 0 0 *ᵥ w = groundEnergy g (m+1) U 0 0 • w) :
    (up m L * (up m L)ᴴ) *ᵥ w = (((m:ℂ)+1-Lᶜ.card)*(L.card-(m:ℂ))) • w := by
  apply acts_on_ground h (hr.trans_le (card_le_univ _))
    (by simp [IsHermitian]) (returning (raise_intertwines h.proper hs m U)
      (H_hermitian ..) (H_hermitian ..)) L _ w he
  rw [← mulVec_mulVec,seed_down hr,mulVec_smul,seed_up hl,smul_smul]

theorem reverse_casimir (h : Connected g U) (hs : Alternating g L)
    (hl : Lᶜ.card ≤ m) (hr : m < L.card)
    (w : Sector X m → ℂ)
    (he : H g m U 0 0 *ᵥ w = groundEnergy g m U 0 0 • w) :
    ((up m L)ᴴ * up m L) *ᵥ w = (((m:ℂ)+1-Lᶜ.card)*(L.card-(m:ℂ))) • w := by
  have ht := raise_intertwines h.proper hs m U
  have ht' := returning (through_adjoint ht (H_hermitian ..) (H_hermitian ..))
    (H_hermitian ..) (H_hermitian ..)
  rw [conjTranspose_conjTranspose] at ht'
  apply acts_on_ground h (hr.le.trans (card_le_univ _)) (by simp [IsHermitian]) ht' L _ w he
  rw [← mulVec_mulVec,seed_up hl,mulVec_smul,seed_down hr,smul_smul,mul_comm]

theorem rotate_entry (h : V.IsHermitian) (B : Mat J) (i : J) :
    rotate h B i i = star (h.eigenvectorBasis i).ofLp ⬝ᵥ B *ᵥ (h.eigenvectorBasis i).ofLp := by
  rw [rotate,Matrix.mul_assoc,Matrix.mul_apply]
  simp only [conjTranspose_apply,h.eigenvectorUnitary_apply,Matrix.mul_apply,dotProduct,
    mulVec,Pi.star_apply]

theorem ground_scalar [Nonempty J] (h : V.IsHermitian) (B : Mat J)
    (he : ∀ w : J → ℂ, V *ᵥ w = bottom h • w → B *ᵥ w = μ • w) :
    groundAverage h B = μ := by
  have hn : (multiplicity h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (multiplicity_pos h).ne'
  rw [groundAverage,div_eq_iff hn,Cold.multiplicity,Complex.ofReal_sum,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : h.eigenvalues i = bottom h
  · have ht : rotate h 1 i i = 1 := by
      rw [rotate,mul_one,show h.eigenvectorUnitary.valᴴ * h.eigenvectorUnitary.val = 1 from
        Unitary.coe_star_mul_self h.eigenvectorUnitary,one_apply_eq]
    rw [rotate_entry,one_mulVec] at ht
    rw [rotate_entry,he _ (by rw [h.mulVec_eigenvectorBasis,hi]),dotProduct_smul,ht,
      smul_eq_mul,mul_one,mul_comm]
  simp [populations,hi]

theorem average_sum {D : Type} (h : V.IsHermitian) (s : Finset D) (B : D → Mat J) :
    groundAverage h (∑ x ∈ s, B x) = ∑ x ∈ s, groundAverage h (B x) := by
  simp only [groundAverage,rotate,Matrix.sum_mul,Matrix.sum_apply,
    ← Finset.sum_div,Finset.mul_sum]
  rw [sum_comm]

theorem average_smul (h : V.IsHermitian) (B : Mat J) (a : ℂ) :
    groundAverage h (a • B) = a * groundAverage h B := by
  simp only [groundAverage,rotate,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,
    ← mul_div_assoc,Finset.mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Magnet

end Exciton
