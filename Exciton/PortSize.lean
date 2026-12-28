module

public import Exciton.SpinProfile

/-! Pointwise control by the top weight and a sum rule for the normalized local amplitudes. -/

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
variable {F T : Mat (Finset X)} {v' : Fock X → ℂ}

variable {N : Mat (Fixed X (m+1))} {P' : Mat (Fixed X (m+2))}

theorem polar_diag (m : ℕ) (x : X) : polar m x =
    diagonal fun i : Sector X m =>
      (if x ∈ i.1.val then (1:ℂ) else 0) + (if x ∈ i.2.val then 1 else 0) - 1 := by
  ext ⟨i,j⟩ ⟨u,v⟩
  by_cases hx : i = u <;> by_cases hy : j = v <;>
    simp [polar,relay,O_diag,kroneckerMap_apply,hx,hy]

theorem polar_psd (m : ℕ) (x : X) :
    (1 - polar m x).PosSemidef ∧ (1 + polar m x).PosSemidef := by
  have ho : (1 : Mat (Sector X m)) = diagonal (fun _ => 1) := by ext; simp [Matrix.one_apply,diagonal_apply]
  rw [ho,polar_diag,diagonal_sub,diagonal_add]
  constructor <;> apply posSemidef_diagonal_iff.mpr <;> intro i <;>
    split_ifs <;> norm_num

theorem polarization_bound (hu : UnitState g U M) (x : X) :
    -1 ≤ polarization M x ∧ polarization M x ≤ 1 := by
  have ht := (polar_psd m x).1.dotProduct_mulVec_nonneg (flat M)
  have ht' := (polar_psd m x).2.dotProduct_mulVec_nonneg (flat M)
  rw [sub_mulVec,one_mulVec,dotProduct_sub,hu.unit,sub_nonneg] at ht
  rw [add_mulVec,one_mulVec,dotProduct_add,hu.unit] at ht'
  exact ⟨neg_le_iff_add_nonneg.mpr (by rw [add_comm]; exact ht'),ht⟩

theorem port_bound (h : Connected g U) (hs : Alternating g L) (hl : Lᶜ.card < L.card) (x : X) :
    port h hl x * ((L.card:ℂ)-Lᶜ.card) ≤ 1 := by
  have hm := h.unit (card_le_univ L)
  have ht := polarization_bound hm x
  rw [spin_profile h hs hl hl.le le_rfl hm,← card_add_card_compl L,Nat.cast_add,
    show 2*(L.card:ℂ)-(L.card+↑Lᶜ.card) = L.card-↑Lᶜ.card by ring] at ht
  by_cases hx : x ∈ L
  · simpa [color,hx] using ht.2
  simpa [color,hx] using ht.1

theorem port_lower (h : Connected g U) (hs : Alternating g L) (hl : Lᶜ.card < L.card) :
    1 ≤ ∑ x ∈ L, (port h hl x).re := by
  let f (x : X) := (color L x * port h hl x).re
  have ht : ∑ x, f x = 1 := by unfold f; rw [← Complex.re_sum,port_sum h hs hl,Complex.one_re]
  have hk : ∑ x ∈ L, f x = ∑ x ∈ L, (port h hl x).re :=
    sum_congr rfl fun x hx => by simp [f,color,hx]
  rw [← ht,← hk]
  exact sum_le_sum_of_subset_of_nonpos (subset_univ L) (fun x _ hx => by
    simpa [f,color,hx] using (Complex.pos_iff.mp (port_pos h hl x)).1.le)

theorem port_exists (h : Connected g U) (hs : Alternating g L) (hl : Lᶜ.card < L.card) :
    ∃ x ∈ L, 1 ≤ L.card * (port h hl x).re := by
  obtain ⟨x,hx,ht⟩ := exists_max_image L (fun x => (port h hl x).re) (card_pos.mp (by omega))
  refine ⟨x,hx,(port_lower h hs hl).trans ?_⟩
  simpa [nsmul_eq_mul] using (sum_le_sum ht)

end Magnet

end Exciton
