module

public import Exciton.Climb

/-! Equality of ground energies throughout the full imbalanced multiplet. -/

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

omit [DecidableEq J] in
theorem weight_pos (hv : v ≠ 0) : 0 < (star v ⬝ᵥ v).re :=
  (Complex.pos_iff.mp (lt_of_le_of_ne (dotProduct_star_self_nonneg v)
    (Ne.symm (mt dotProduct_star_self_eq_zero.mp hv)))).1

theorem minimum_le [Nonempty J] (h : V.IsHermitian) (hv : v ≠ 0)
    (he : V *ᵥ v = e • v) : bottom h ≤ e := by
  have ht := ((lowest_psd h).dotProduct_mulVec_nonneg v).1
  rw [sub_mulVec,smul_mulVec,one_mulVec,he,dotProduct_sub,dotProduct_smul,
    dotProduct_smul,Complex.sub_re,Complex.smul_re,Complex.smul_re,smul_eq_mul,
    smul_eq_mul,Complex.zero_re,sub_nonneg] at ht
  exact le_of_mul_le_mul_right ht (weight_pos hv)

omit [DecidableEq I] [DecidableEq J] in
theorem through_vec {W : Matrix I J ℂ} (h : Through W A V)
    (he : V *ᵥ v = e • v) : A *ᵥ (W *ᵥ v) = e • (W *ᵥ v) := by
  rw [mulVec_mulVec,h,← mulVec_mulVec,he,mulVec_smul]

omit [DecidableEq I] [DecidableEq J] in
theorem through_adjoint {W : Matrix I J ℂ} (h : Through W A V)
    (ha : A.IsHermitian) (hv : V.IsHermitian) : Through Wᴴ V A := by
  rw [Through] at h
  simpa only [Through,conjTranspose_mul,ha.eq,hv.eq] using congrArg Matrix.conjTranspose h.symm

theorem adjacent_energy (h : Connected g U) (hs : Alternating g L)
    (hl : Lᶜ.card ≤ m) (hr : m < L.card) :
    groundEnergy g (m+1) U 0 0 = groundEnergy g m U 0 0 := by
  have hn : m+1 ≤ Fintype.card X := hr.trans_le (card_le_univ _)
  have hm : m ≤ Fintype.card X := (Nat.le_succ _).trans hn
  let _ := fixed_nonempty hm
  let _ := fixed_nonempty hn
  have ht := raise_intertwines h.proper hs m U
  apply le_antisymm
  · obtain ⟨A,ha,_,he,_⟩ := h.ground hm
    exact minimum_le (H_hermitian ..) (up_live hl hr ha) (through_vec ht he)
  obtain ⟨A,ha,_,he,_⟩ := h.ground hn
  exact minimum_le (H_hermitian ..) (down_live hl hr ha)
    (through_vec (through_adjoint ht (H_hermitian ..) (H_hermitian ..)) he)

theorem constant_energy (h : Connected g U) (hs : Alternating g L)
    (hl : Lᶜ.card ≤ m) (hr : m ≤ L.card) :
    groundEnergy g m U 0 0 = groundEnergy g Lᶜ.card U 0 0 := by
  induction m,hl using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [adjacent_energy h hs hk hr,ih (by omega)]

theorem same_ground (h : Connected g U) (hm : m ≤ Fintype.card X)
    (ha : First g U M) (hn : M ≠ 0) {v : Sector X m → ℂ}
    (he : H g m U 0 0 *ᵥ v = groundEnergy g m U 0 0 • v) :
    ∃ z : ℂ, v = z • flat M := by
  let N : Mat (Fixed X m) := Matrix.of (fun i j => v (i,j))
  have hh := h.simple hm ha (show First g U N from he) hn
  exact ⟨_,congrArg flat hh⟩

theorem eigen_norm (h : Connected g U) (hm : m ≤ Fintype.card X)
    (hc : M.PosDef) (ha : First g U M)
    {W : Mat (Sector X m)} (hw : W.IsHermitian)
    (ht : Through W (H g m U 0 0) (H g m U 0 0))
    (L : Finset X) {z : ℂ} (hz : W *ᵥ seed m L = z • seed m L) :
    W *ᵥ flat M = z • flat M := by
  have hp := seed_positive hm hc L
  have hn : M ≠ 0 := by intro he; simp [he] at hp
  obtain ⟨u,hu⟩ := same_ground h hm ha hn (through_vec ht ha)
  have hu' := inner_swap (R := W) (u := flat M) (w := seed m L)
  rw [hu,hw.eq,hz,star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hu'
  have hs := mul_right_cancel₀ hp.ne' hu'
  have hr := inner_swap (R := W) (u := flat M) (w := flat M)
  rw [hw.eq,hu,star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hr
  have hn' : flat M ≠ 0 := fun h' => hn (flat_inj h')
  have hy := mul_right_cancel₀ (ne_of_gt (lt_of_le_of_ne (dotProduct_star_self_nonneg _)
    (Ne.symm (mt dotProduct_star_self_eq_zero.mp hn')))) hr
  rwa [← hs,hy]

end Magnet

end Exciton
