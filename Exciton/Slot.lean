module

public import Exciton.CountBlocks
public import Exciton.Selection

/-! Isometric placement of the canonical eigenspaces in the charge-centered operator. -/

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

def slot (m : ℕ) : Matrix (Fock X) (Sector X m) ℂ :=
  Matrix.of fun i j => if i = embed m j then 1 else 0

theorem read_slot (m : ℕ) (w : Fock X → ℂ) :
    (slot m)ᴴ *ᵥ w = fun i => w (embed m i) := by
  funext i
  simp [slot,mulVec,dotProduct,ite_mul]

theorem write_slot (m : ℕ) (w : Sector X m → ℂ) (i : Sector X m) :
    (slot m *ᵥ w) (embed m i) = w i := by
  simp [slot,mulVec,dotProduct,ite_mul,(Orbital.embed_inj m).eq_iff]

theorem slot_faithful {w : Sector X m → ℂ} (hw : w ≠ 0) : slot m *ᵥ w ≠ 0 := by
  intro hh
  exact hw (funext fun i => by rw [← write_slot m w i,hh]; rfl)

theorem slot_orthogonal (m : ℕ) {i : Fock X} (w : Sector X m → ℂ)
    (hi : counts i ≠ (m,m)) : (slot m *ᵥ w) i = 0 := by
  have hs (j : Sector X m) : i ≠ embed m j := by
    rintro rfl
    exact hi (Prod.ext j.1.property j.2.property)
  simp [slot,mulVec,dotProduct,hs]

theorem slot_pull (hg : Proper g) (m : ℕ) (U : ℝ) :
    Through (slot m)ᴴ (H g m U 0 0) (atHalf g U) := by
  rw [Through,← atHalf_block g m U]
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [slot,conjTranspose_apply,of_apply,apply_ite,star_one,star_zero,
    ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  by_cases hc : counts j = (m,m)
  · let a : Sector X m := (⟨j.1,congrArg Prod.fst hc⟩,⟨j.2,congrArg Prod.snd hc⟩)
    have he : j = embed m a := rfl
    simp [he,(Orbital.embed_inj m).eq_iff,block]
  have hz : atHalf g U (embed m i) j = 0 := by
    by_contra hn
    exact hc (((atHalf_conserves hg U) _ _ hn).symm.trans (Prod.ext i.1.property i.2.property))
  have hs (k : Sector X m) : j ≠ embed m k := by
    rintro rfl
    exact hc (Prod.ext k.1.property k.2.property)
  simp [hs,hz]

theorem slot_push (hg : Proper g) (m : ℕ) (U : ℝ) :
    Through (slot m) (atHalf g U) (H g m U 0 0) := by
  simpa only [conjTranspose_conjTranspose] using through_adjoint (slot_pull hg m U)
    (H_hermitian ..) (atHalf_hermitian ..)

theorem choose_ground [Nonempty J] (hv : V.IsHermitian) :
    ∃ w : J → ℂ, w ≠ 0 ∧ V *ᵥ w = bottom hv • w := by
  obtain ⟨i,hi⟩ := (lowest hv).1
  refine ⟨(hv.eigenvectorBasis i).ofLp,?_,by rw [hv.mulVec_eigenvectorBasis,hi]⟩
  exact fun h => hv.eigenvectorBasis.orthonormal.ne_zero i (by ext j; exact congrFun h j)

theorem ambient_le (hg : Proper g) (hm : m ≤ Fintype.card X) (U : ℝ) :
    bottom (atHalf_hermitian g U) ≤ groundEnergy g m U 0 0 := by
  let _ := fixed_nonempty hm
  obtain ⟨w,hw,he⟩ := choose_ground (H_hermitian g m U 0 0)
  exact minimum_le (atHalf_hermitian ..) (slot_faithful hw) (through_vec (slot_push hg m U) he)

end Magnet

end Exciton
