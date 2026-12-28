module

public import Exciton.ShipErase
public import Exciton.ShadeMatch

/-! Normalized traces of arbitrary operators on disjoint fermion sets factor even before parity restrictions. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {p : X → Z} {q : Y → Z} {u : X → Y}
    {A : Mat (Fock X)} {B C : Mat (Fock Z)} {D : Mat (Fock Y)}

def meanTrace {I : Type} [Fintype I] (B : Mat I) :=
  B.trace / (Fintype.card I:ℂ)

section
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

@[simp] theorem mean_one : meanTrace (1:Mat I) = 1 := by
  simp [meanTrace,trace]

theorem mean_bound (A : Mat I) : ‖meanTrace A‖ ≤ ‖A‖ := by
  rw [meanTrace,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity),trace]
  have he (i : I) : ‖A.diag i‖ ≤ ‖A‖ := by
    let P := Matrix.single i i (1:ℂ)
    have hs : Pᴴ * P = P := by simp [P]
    have hn : ‖P‖ = 1 := by
      have hp : 0 < ‖P‖ := norm_pos_iff.mpr (by
        intro hz
        have hh := congrFun (congrFun hz i) i
        simp [P] at hh)
      have hq := l2_opNorm_conjTranspose_mul_self P
      rw [hs] at hq
      nlinarith
    have hh : ‖P*A*P‖ ≤ ‖A‖ := by
      apply (norm_mul_le ..).trans
      rw [hn,mul_one]
      exact (norm_mul_le ..).trans (by rw [hn,one_mul])
    have hf : P*A*P = A.diag i • P := by
      ext j k
      simp [P,Matrix.mul_apply,Matrix.single_apply,ite_and,ite_mul,mul_ite,eq_comm]
      split_ifs <;> simp_all
    rwa [hf,norm_smul,hn,mul_one] at hh
  exact (norm_sum_le ..).trans ((sum_le_sum (fun i _ => he i)).trans (by simp [mul_comm]))

end

theorem mean_split (hp : Function.Injective p) (A : Mat (Fock X))
    (hc : ∀ D, Commute (ship hp D) B) :
    meanTrace (ship hp A * B) = meanTrace A * meanTrace B := by
  have hh := trace_factor hp hc A
  have hx : (Fintype.card (Fock X):ℂ) ≠ 0 := by positivity
  have hz : (Fintype.card (Fock Z):ℂ) ≠ 0 := by positivity
  unfold meanTrace
  field_simp
  rwa [mul_comm _ (Fintype.card (Fock X):ℂ)]

theorem mean_ship (hp : Function.Injective p) (A : Mat (Fock X)) :
    meanTrace (ship hp A) = meanTrace A := by
  simpa using mean_split (B:=1) hp A (fun _ => Commute.one_right _)

theorem mean_pair (hp : Function.Injective p) (hq : Function.Injective q)
    (he : Function.Injective (Sum.elim p q)) (A : Mat (Fock X)) (D : Mat (Fock Y)) :
    meanTrace (ship hp A * ship hq D) = meanTrace (ship hp A) * meanTrace (ship hq D) := by
  have hc := mean_split (B:=ship hq (diagonal D.diag)) hp A
    (even_commute hp hq he (counts_shade (diagonal_counts _)))
  rw [mean_ship hq] at hc
  rw [mean_ship hp,mean_ship hq]
  unfold meanTrace at hc ⊢
  rw [erase_second hp hq he,trace_diagonal] at hc
  exact hc

end Embed

end Exciton
