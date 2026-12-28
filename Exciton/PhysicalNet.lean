module

public import Exciton.Assembly
public import Exciton.PhysicalParts

/-! Gluing preserves the full two-layer Hamiltonian including the common on-site repulsion. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β : ℝ}
variable {π : Z → T} {G : Links T ι} {g : Net Z R} {a : T} {i j : ι}
    {α : R → ι} {r : R} {θ : R → ℝ} {S : Mat (Finset Z)} {W : Mat (Fock Z)}

namespace Layout
variable (D : Layout T Z U)

def offset := ∑ a, (D.piece a).energy

omit [DecidableEq T] in
theorem motion_dense :
    motion D.dense 0 = ∑ a, path (D.piece a).p (D.piece a).f 0 := by
  rw [motion,Fintype.sum_sigma]; rfl

omit [DecidableEq T] in
theorem strong_sum :
    D.total = (U • ∑ z : Z, siteOp z) - (motion D.dense 0 + (motion D.dense 0)ᴴ)
      - D.offset • 1 := by
  simp only [total,A,Island.localH,isolated,localEnergy,sum_sub_distrib,
    ← Finset.smul_sum,D.sites,← Finset.sum_smul,offset,Island.energy,
    D.motion_dense,conjTranspose_sum,sum_add_distrib]

omit [DecidableEq T] in
theorem kinetic (g : Net Z R) (t : ℝ) (θ : R → ℝ) :
    motion (D.assemble g t) (D.twist θ) = motion D.dense 0 + t • motion g θ := by
  simp only [motion,Fintype.sum_sum_type,assemble,twist,Sum.elim_inl,Sum.elim_inr,Finset.smul_sum]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [weight,weight,← Complex.coe_smul,Complex.ofReal_mul,mul_assoc,mul_smul]

omit [DecidableEq T] in
theorem centered (hg : Proper g) (t : ℝ) (θ : R → ℝ) :
    D.total + t • (-(motion g θ + (motion g θ)ᴴ)) =
      centeredFlow (D.assemble g t) U (D.twist θ) - D.offset • 1 := by
  rw [D.strong_sum,centeredFlow_eq (D.proper hg t),D.kinetic,conjTranspose_add,
    conjTranspose_smul,star_trivial,smul_neg,smul_add]
  unfold siteOp
  abel

end Layout


end Embed

end Exciton
