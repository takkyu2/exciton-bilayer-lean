module

public import Exciton.Dissipative

/-! Charge-changing virtual propagation, with a strict sign despite interference of different contacts. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J X : Type} [Fintype I] [Fintype J] [Fintype X]
  {K N : Mat I} {L M : Mat J} {D : X → Mat I} {F : X → Mat J}
  {A B T : Matrix I J ℂ} {U : ℝ}


structure Rest (K : Mat I) (D : X → Mat I) (U : ℝ) (N : Mat I) : Prop where
  drift : K.IsHermitian
  probes : ∀ x, (D x).IsHermitian
  positive : N.PosDef
  equilibrium : loss K K D D U N = 0

def Distinguishes (D : X → Mat I) (F : X → Mat J) :=
  ∀ A : Matrix I J ℂ, (∀ x, jump D F A x = 0) → A = 0

def pairing (N : Mat I) (T B : Matrix I J ℂ) := (N * (T * Bᴴ + B * Tᴴ)).trace

theorem Rest.observes (hn : Rest K D U N) (R : Mat I) :
    (N * loss K K D D U R).trace = 0 := by
  apply trace_loss
  simp only [hn.drift.eq,fun x => (hn.probes x).eq,hn.equilibrium]

theorem current_identity (hn : Rest K D U N) (hm : Rest L F U M)
    (he : loss K L D F U (A*M) = T*M) :
    pairing N T (A*M) =
      U • ∑ x, (N * (jump D F A x * M * (jump D F A x)ᴴ)).trace := by
  have h := product_law hm.positive.isHermitian K L D F U A
  rw [hm.equilibrium,Matrix.mul_zero,Matrix.zero_mul,add_zero,he] at h
  have hh := congrArg (fun B => (N*B).trace) h
  simp only [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_sum,trace_add,trace_smul,trace_sum,
    hn.observes,zero_add,conjTranspose_mul,hm.positive.isHermitian.eq,Matrix.mul_assoc] at hh
  simpa only [pairing,Matrix.mul_add,trace_add,conjTranspose_mul,hm.positive.isHermitian.eq,
    Matrix.mul_assoc] using hh

variable [DecidableEq I] [DecidableEq J]

omit [DecidableEq J] in
theorem Distinguishes.strict (hd : Distinguishes D F) (hn : Rest K D U N) (hm : Rest L F U M)
    (hu : 0 < U) (ha : A ≠ 0) (he : loss K L D F U (A*M) = T*M) :
    0 < pairing N T (A*M) := by
  rw [current_identity hn hm he,← Complex.coe_smul,smul_eq_mul]
  apply mul_pos (by exact_mod_cast hu)
  obtain ⟨x,hx⟩ : ∃ x, jump D F A x ≠ 0 := by
    by_contra! hk
    exact ha (hd _ hk)
  have hp (i) := hm.positive.posSemidef.mul_mul_conjTranspose_same (jump D F A i)
  refine sum_pos' (fun i _ => positive_trace hn.positive.posSemidef (hp i)) ⟨x,mem_univ _,?_⟩
  exact trace_strict hn.positive (hp x) (sandwich_ne hm.positive hx)

theorem Distinguishes.positive (hd : Distinguishes D F) (hn : Rest K D U N) (hm : Rest L F U M)
    (hu : 0 < U) (hb : B ≠ 0) (he : loss K L D F U B = T*M) :
    0 < pairing N T B := by
  let A := B*M⁻¹
  have hab : A*M = B := by
    rw [show A = B*M⁻¹ from rfl,Matrix.mul_assoc,nonsing_inv_mul _
      ((isUnit_iff_isUnit_det _).mp hm.positive.isUnit),Matrix.mul_one]
  rw [← hab]; rw [← hab] at he
  exact hd.strict hn hm hu (by intro h; rw [← hab,h,Matrix.zero_mul] at hb; contradiction) he

theorem Distinguishes.invertible (hd : Distinguishes D F) (hn : Rest K D U N)
    (hm : Rest L F U M) (hu : 0 < U) : Function.Bijective (loss K L D F U) := by
  suffices hh : Function.Injective (loss K L D F U) from
    ⟨hh,LinearMap.injective_iff_surjective.mp hh⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro B he
  by_contra hb
  have ht := hd.positive hn hm hu hb (T := 0) (by rwa [Matrix.zero_mul])
  simp [pairing] at ht


end Virtual

end Exciton
