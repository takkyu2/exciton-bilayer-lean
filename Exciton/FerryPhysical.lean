module

public import Exciton.Ferry
public import Exciton.AxialTrace

/-! Exact return from the marked array trace to the physical canonical correlator. -/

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
variable {c : T}
variable {s : Finset T}
variable {M N : Mat (Fock Z)} {H H' : Mat D.Config}
variable {δ ϕ : ι → ℝ}
open Defect
variable {m k : ℕ} {ν η : ℝ}
variable {w x : ℝ} {V : ι → Mat (Fock Z)}
variable {K : ℕ}
variable {L p n : ℕ} {y : ℝ}

open Thermal
variable {u v τ : ℝ}
variable {C : ℝ}

omit [DecidableEq T] in
theorem read_physical (hg : Proper g) (α : R → ι) (m : ℕ) (hm : m ≤ Fintype.card Z)
    (β t : ℝ) (x y : Z) :
    (exp (D.thermal (bundle α g 0) β t) * sectionAt Z m m * observe x y).trace.re =
      D.packet α g 0 m β t * (Exciton.G (D.assemble g t) m U β 0 x y).re := by
  have hc := (D.keep_total m).add_left ((Commute.sum_left univ _ _ fun i _ =>
    keep_bundle m α g 0 i).smul_left t)
  have hh := ((close (slot_unit m) hc).real (-β)).exp
  rw [D.block_eq hg,D.twist_zero,neg_zero,smul_sub,smul_smul,neg_mul,
    neg_smul (β*_),sub_neg_eq_add,Matrix.exp_add_of_commute _ _
    ((Commute.one_right _).smul_right _),exp_real_one,Matrix.mul_smul,Matrix.mul_one] at hh
  unfold Through at hh
  rw [observe_eq,D.packet_eq hg,D.twist_zero,neg_zero,Exciton.G,Complex.div_ofReal_re,
    mul_assoc (Real.exp _),mul_div_cancel₀ _ (Z_pos _ hm _ _ _ _).ne',section_equal,thermal,bare,
    ← Matrix.mul_assoc _ (slot m),hh,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,trace_smul,
    Complex.smul_re,smul_eq_mul]
  rw [← corner_eq_block,corner,Matrix.mul_assoc (slot m),Matrix.mul_assoc (slot m),
    Matrix.trace_mul_comm (slot m)]
  simp only [heat,Matrix.mul_assoc]

end Layout

end Embed

end Exciton
