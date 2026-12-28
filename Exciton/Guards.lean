module

public import Exciton.Cone

/-! The kernel of a positive eigenmatrix is invariant under every local number and the drift. -/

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
variable {H : Mat (I × I)} {X : Type} [Fintype X] {P : X → Mat I} {U e : ℝ}

def Guards (C A : Mat I) := ∀ v, C *ᵥ v = 0 → C *ᵥ (A *ᵥ v) = 0

omit [DecidableEq I] in
theorem Guards.sub (h : Guards C A) (k : Guards C B) : Guards C (A-B) := by
  intro v hv
  rw [sub_mulVec,mulVec_sub,h v hv,k v hv,sub_self]

omit [DecidableEq I] in
theorem Guards.mul (h : Guards C A) (k : Guards C B) : Guards C (A*B) := by
  intro v hv
  rw [← mulVec_mulVec]
  exact h _ (k _ hv)

omit [DecidableEq I] in
theorem Guards.cancel (hr : r ≠ 0) (h : Guards C (r • A)) : Guards C A := by
  intro v hv
  have ht := h v hv
  rw [smul_mulVec,mulVec_smul] at ht
  exact (smul_eq_zero.mp ht).resolve_left hr

theorem Guards.unit (C : Mat I) : Guards C 1 := by
  intro v hv
  rwa [one_mulVec]

theorem Ground.guards (h : Ground H e C) (hh : -H = generator K K P U)
    (hu : 0 < U) (hc : C.PosSemidef) :
    (∀ x, Guards C (P x)ᴴ) ∧ Guards C Kᴴ := by
  have he (v : I → ℂ) (hv : C *ᵥ v = 0) :
      C *ᵥ (Kᴴ *ᵥ v) + U • ∑ x, P x *ᵥ (C *ᵥ ((P x)ᴴ *ᵥ v)) = 0 := by
    have ht := congrArg (fun M : Mat I => M *ᵥ v) ((ground_iff hh).mp h)
    simpa only [act,add_mulVec,smul_mulVec,sum_mulVec,← mulVec_mulVec,hv,mulVec_zero,
      zero_add,smul_zero] using ht
  have hp (x : X) : Guards C (P x)ᴴ := by
    intro v hv
    have ht := congrArg (fun w : I → ℂ => star v ⬝ᵥ w) (he v hv)
    have hv' : star v ᵥ* C = 0 := by
      rw [← hc.isHermitian.eq,← star_mulVec,hv,star_zero]
    have hs (x : X) : star v ⬝ᵥ P x *ᵥ (C *ᵥ ((P x)ᴴ *ᵥ v)) =
        star ((P x)ᴴ *ᵥ v) ⬝ᵥ C *ᵥ ((P x)ᴴ *ᵥ v) := by
      rw [dotProduct_mulVec,star_mulVec,conjTranspose_conjTranspose]
    rw [dotProduct_add,dotProduct_mulVec,hv',zero_dotProduct,zero_add,dotProduct_smul,
      dotProduct_sum,dotProduct_zero] at ht
    simp_rw [hs] at ht
    exact hc.dotProduct_mulVec_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg (fun i _ => hc.dotProduct_mulVec_nonneg ((P i)ᴴ *ᵥ v))).mp
        ((smul_eq_zero.mp ht).resolve_left hu.ne') x (mem_univ _))
  refine ⟨hp,fun v hv => ?_⟩
  have ht := he v hv
  simpa only [fun x => hp x v hv,mulVec_zero,sum_const_zero,smul_zero,add_zero] using ht

end Magnet

end Exciton
