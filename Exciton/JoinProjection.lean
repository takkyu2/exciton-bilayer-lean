module

public import Exciton.LayerMass

/-! Projecting onto a physical canonical sector keeps exactly the product weights with the prescribed sum. -/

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
    {M : Mat (Fixed X m)} {P : Mat (Fixed Y n)}
    {N : Mat (Fixed X (m+1))} {Q : Mat (Fixed Y (n+1))}

variable {V : Major X Y} {r : ℕ}

theorem Reorder.counts (h : Reorder V) (M : Mat (Fixed X m)) (P : Mat (Fixed Y n))
    (i : Fock (X ⊕ Y)) (hi : ((twoLayer V)ᴴ *ᵥ population M P) i ≠ 0) :
    Magnet.counts i = (m+n,m+n) := by
  have ht (b : Bool) : kind b i = m+n := by
    have he : species (Magnet.mass (X ⊕ Y)) b *ᵥ ((twoLayer V)ᴴ *ᵥ population M P) =
        ((m+n:ℕ):ℂ) • ((twoLayer V)ᴴ *ᵥ population M P) := by
      rw [mulVec_mulVec,h.adjoint_layers,← mulVec_mulVec,layer_counts,mulVec_smul]
    rw [species_diag] at he
    have hh := congrFun he i
    rw [mulVec_diagonal,Pi.smul_apply,smul_eq_mul] at hh
    exact_mod_cast (mul_right_cancel₀ hi hh)
  exact Prod.ext (ht false) (ht true)

theorem preserve_slot (w : Fock X → ℂ) (r : ℕ)
    (h : ∀ i, w i ≠ 0 → counts i = (m,m)) :
    slot r *ᵥ (slot r)ᴴ *ᵥ w = if m = r then w else 0 := by
  funext i
  by_cases he : counts i = (r,r)
  · let a : Sector X r := (⟨i.1,congrArg Prod.fst he⟩,⟨i.2,congrArg Prod.snd he⟩)
    change (slot r *ᵥ (slot r)ᴴ *ᵥ w) (embed r a) = _
    rw [write_slot,read_slot]
    split
    · rfl
    next hn =>
      by_contra hc
      exact hn (congrArg Prod.fst ((h i hc).symm.trans he))
  rw [slot_orthogonal _ _ he]
  split
  · next hs =>
      subst r
      exact (show w i = 0 from by by_contra hn; exact he (h i hn)).symm
  rfl

theorem Reorder.project (h : Reorder V) (M : Mat (Fixed X m)) (P : Mat (Fixed Y n)) (r : ℕ) :
    (enter V r * (enter V r)ᴴ) *ᵥ population M P =
      if m+n = r then population M P else 0 := by
  rw [enter,conjTranspose_mul,← mulVec_mulVec,← mulVec_mulVec,← mulVec_mulVec,
    preserve_slot _ r (h.counts M P)]
  split
  · rw [mulVec_mulVec,h.both,one_mulVec]
  exact mulVec_zero _


end Virtual

end Exciton
