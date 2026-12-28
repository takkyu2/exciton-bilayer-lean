module

public import Exciton.SpinAxis

/-! First variation of the canonical trace as a sum of marked bond currents. -/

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

variable {f : ℝ → ℝ → ℝ} {μ : ℝ}

variable {z : T → ℂ} {r₀ : ℝ}

variable {l : ι → ℂ}

open Expansion

open Ribbon Cascade
variable {M₀ : Mat (Fock Z)} {b' : ℝ}
open Rotation Orbital
variable {Λ : T → Mat (Fock Z)}
variable {ℰ 𝒜 𝒟 : Finset (Fin n × T)} {o : Fin n × T} {j₀ : Fin n}
variable {F : (Fin n × T) → ℂ}
variable {J : ι → Mat (Fock Z)} {ζ : ℂ}
open scoped Kronecker
variable {x₁ x₂ : Z} {u₀ : ℝ}

omit [Fintype T] [DecidableEq ι] in
theorem rotate_zero (G : Links T ι) (V : ι → Mat (Fock Z)) (δ : ι → ℝ) :
    D.rotate G V δ 0 = ∑ i, V i := by simp [rotate,actBy]

omit [Fintype T] [Fintype ι] [DecidableEq ι] in
theorem axis_jab (G : Links T ι) (δ : ι → ℝ) (V : ι → Mat (Fock Z)) (i : ι) :
    bracket (D.blockAxis G δ i) (V i) = Complex.I • jab G V D.localQ δ i := by
  rw [blockAxis,spinAxis,Virtual.opposite,map_smul,← smul_neg,← Virtual.opposite,
    jab,smul_smul,mul_comm]

omit [Fintype T] [DecidableEq ι] in
theorem rotate_change (G : Links T ι) (V : ι → Mat (Fock Z)) (δ : ι → ℝ) (s : ℝ) :
    HasDerivAt (D.rotate G V δ) (Complex.I • D.rotate G (jab G V D.localQ δ) δ s) s := by
  unfold rotate
  rw [Finset.smul_sum]
  refine HasDerivAt.fun_sum fun i _ => ?_
  simpa only [zero_add,D.axis_jab,act_scale] using
    action_deriv (hasDerivAt_const s (V i)) (D.blockAxis G δ i)

omit [Fintype T] in
theorem rotate_keep (G : Links T ι) (α : R → ι) (g : Net Z R) (δ : ι → ℝ) (s : ℝ) (m : ℕ) :
    Commute (D.rotate G (bundle α g 0) δ s) (sectionAt Z m m) := by
  refine Commute.sum_left _ _ _ fun i _ => Commute.symm (act_comm ?_ ?_)
  · exact (((D.q_section ..).symm.smul_right _).smul_right _)
  rw [section_equal]
  exact (keep_bundle ..).symm

def fluxBook (M : Mat (Fock Z)) (β t : ℝ) (G : Links T ι) (V : ι → Mat (Fock Z))
    (δ : ι → ℝ) (s : ℝ) :=
  D.viewAt M β t (D.rotate G V δ s)

def pointBook (M : Mat (Fock Z)) (β t : ℝ) (G : Links T ι) (V : ι → Mat (Fock Z))
    (δ : ι → ℝ) (i : ι) (s : ℝ) :=
  D.fluxBook (actBy (s • D.blockAxis G δ i) (jab G V D.localQ δ i) * M) β t G V δ s

theorem flux_derivative (β t : ℝ) (G : Links T ι) (α : R → ι) (g : Net Z R)
    (δ : ι → ℝ) (s : ℝ) (m : ℕ) :
    HasDerivAt (D.fluxBook (sectionAt Z m m) β t G (bundle α g 0) δ)
      (((-β:ℝ):ℂ) * t * Complex.I *
        ∑ i, D.pointBook (sectionAt Z m m) β t G (bundle α g 0) δ i s) s := by
  have h := pressure_with ((((D.rotate_change G (bundle α g 0) δ s).const_smul t).const_add
    D.total).const_smul (-β))
    ((((show Commute (sectionAt Z m m) D.total by
      rw [section_equal]; exact (D.keep_total _).symm).add_right
      ((D.rotate_keep G α g δ s m).symm.smul_right t))).smul_right (-β))
  unfold pointBook fluxBook viewAt
  convert h using 1
  have he (Y P : Mat (Fock Z)) (B : ι → Mat (Fock Z)) :
      (∑ i, (B i * P * Y).trace) = (P * (Y * ∑ i, B i)).trace := by
    rw [← trace_sum,← Matrix.sum_mul,← Matrix.sum_mul,Matrix.mul_assoc,Matrix.trace_mul_comm,
      Matrix.mul_assoc]
  rw [he]
  simp only [← Complex.coe_smul,Matrix.mul_smul,trace_smul,smul_eq_mul,mul_assoc,Pi.smul_apply,rotate]

end Layout


end Embed

end Exciton
