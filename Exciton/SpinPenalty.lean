module

public import Exciton.CountPenalty
public import Exciton.FullBasis

/-! All-ground contribution with a penalty on the original canonical count. -/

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

def weighted (m : ℕ) (H : Mat D.Config) (x ν : ℝ) :=
  ∑ u, Real.exp (-(ν * |(D.filling u:ℝ) - m|)) * (exp ((-x) • H) u u).re

theorem exp_tax (u v : D.Config) (m : ℕ) (ν : ℝ) :
    exp (tax (electrons Z) m ν) * D.spinUnit u v =
      (Real.exp (-(ν * |(D.filling u:ℝ) - m|))) • D.spinUnit u v := by
  ext i j
  rw [tax,levels,exp_entries,diagonal_mul,Matrix.smul_apply,Complex.real_smul,Complex.ofReal_exp]
  by_cases h : D.spinUnit u v i j = 0
  · simp [h]
  have hk : i.1.card = D.filling u := congrArg Prod.fst (D.spin_count u v i j h)
  rw [electrons,hk]

theorem active_action (h : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ) (w x : ℝ) :
    D.MovesAs (D.active G (bundle α g θ) w x) ((-x) • D.network G g α δ ϕ) := by
  intro u v
  rw [active,Matrix.add_mul,Matrix.smul_mul,D.total_low,smul_zero,zero_add]
  exact ((D.cluster_action h hθ).scale (-x)) u v

theorem weighted_eq (h : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ)
    (m : ℕ) (w x ν : ℝ) :
    massOf (D.force univ) (D.biased G (bundle α g θ) w x m ν) =
      D.weighted m (D.network G g α δ ϕ) x ν := by
  have ht := (D.active_action h hθ w x).heat (-1)
  rw [neg_neg,one_smul,one_smul] at ht
  rw [massOf,D.full_basis,Matrix.mul_sum,trace_sum,Complex.re_sum,weighted]
  refine sum_congr rfl fun u _ => ?_
  rw [biased,Matrix.exp_add_of_commute _ _ (tax_comm (D.active_count G α g θ w x) m ν),
    Matrix.mul_assoc,D.exp_tax,Matrix.mul_smul,trace_smul,ht.trace,Complex.real_smul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

end Layout

end Embed

end Exciton
