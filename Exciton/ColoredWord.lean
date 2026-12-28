module

public import Exciton.MarkedBond

/-! A single holomorphic word simultaneously tracks vertex masks and one contact source. -/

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

def colored (G : Links T ι) (V J : ι → Mat (Fock Z)) (M : Mat (Fock Z))
    (τ t : ℝ) (o : Fin n × T) (ζ : ℂ) (F : (Fin n × T) → ℂ) :=
  book M (D.drape F) D.total τ t (play G V F + ζ • poke G J F o)

omit [DecidableEq ι] in
theorem colored_trace (G : Links T ι) (V J : ι → Mat (Fock Z)) (M : Mat (Fock Z))
    (τ t : ℝ) (o : Fin n × T) (ζ : ℂ) (F : (Fin n × T) → ℂ) :
    D.colored G V J M τ t o ζ F =
      (M * Cascade.row (fun j => D.stripe (fun a => F (j,a)) (hit G V J o ζ F j) τ t)).trace := by
  have he (j : Fin n) : (play G V F + ζ • poke G J F o) j = ∑ i, hit G V J o ζ F j i := by
    simp only [Pi.add_apply,Pi.smul_apply,play,poke,hit,smul_add,Finset.smul_sum,
      sum_add_distrib,smul_comm ζ]
  unfold colored book
  simp only [he,drape,leaf,stripe,thermal,bare]

omit [DecidableEq ι] in
theorem colored_along (G : Links T ι) (V J : ι → Mat (Fock Z)) (M : Mat (Fock Z))
    (τ t : ℝ) (o : Fin n × T) (ζ : ℂ) : Along (D.colored G V J M τ t o ζ) := by
  intro x i
  simp_rw [colored_trace]
  apply (traceLinearMap (Fock Z) ℂ ℂ).toContinuousLinearMap.differentiable.comp
  apply Differentiable.const_mul
  apply row_diff
  intro j
  unfold stripe
  have hc (a : T) : Differentiable ℂ fun z : ℂ => (x + z • mask {i}) (j,a) := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop
  apply Differentiable.fun_mul (D.gates_diff univ hc)
  apply diff_exp.comp
  unfold thermal bare hit feed
  simp_rw [← Complex.coe_smul]
  apply Differentiable.fun_smul (differentiable_const _)
  apply Differentiable.fun_add (differentiable_const _)
  apply Differentiable.fun_smul (differentiable_const _)
  exact Differentiable.fun_sum fun i _ => ((hc _).mul (hc _)).smul (differentiable_const _)

end Layout


end Embed

end Exciton
