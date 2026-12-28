module

public import Exciton.ResponseControl

/-! Removing all gates exactly recovers a single canonical heat exponential. -/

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

def viewAt (M : Mat (Fock Z)) (β t : ℝ) (Y : Mat (Fock Z)) :=
  (M * exp ((-β) • (D.total + t • Y))).trace

def beam (M : Mat (Fock Z)) (β t : ℝ) (Y : Mat (Fock Z)) :=
  fderiv ℂ (D.viewAt M β t) Y

omit [DecidableEq T] in
theorem view_diff (M : Mat (Fock Z)) (β t : ℝ) :
    Differentiable ℂ (D.viewAt M β t) := by
  have he : Differentiable ℂ (exp : Mat (Fock Z) → Mat (Fock Z)) :=
    fun x => (exp_analytic (𝕂:=ℂ) x).differentiableAt
  apply (traceLinearMap (Fock Z) ℂ ℂ).toContinuousLinearMap.differentiable.comp
  apply Differentiable.const_mul
  apply he.comp
  exact ((differentiable_const D.total).add ((differentiable_id).const_smul t)).const_smul (-β)

omit [DecidableEq T] in
theorem beam_line (M : Mat (Fock Z)) (β t : ℝ) (Y J : Mat (Fock Z)) :
    HasDerivAt (fun z : ℂ => D.viewAt M β t (Y+z • J)) (D.beam M β t Y J) 0 := by
  have h := ((hasDerivAt_id' (0:ℂ)).smul_const J).const_add Y
  simpa [Function.comp_def,beam] using
    (D.view_diff M β t _).hasFDerivAt.comp_hasDerivAt _ h

omit [DecidableEq ι] in
theorem response_sum (G : Links T ι) (V J : ι → Mat (Fock Z)) (M : Mat (Fock Z))
    (τ t : ℝ) (n : ℕ) :
    ∑ o : Fin n × T, D.response G V J M τ t o univ =
      D.beam M (n*τ) t (∑ i, V i) (∑ i, J i) := by
  unfold response
  rw [← map_sum,poke_all]
  have hd := slope_line M (D.drape (mask univ)) D.total τ t (play G V
    (mask (univ : Finset (Fin n × T)))) (play G J (mask univ))
  have he (ζ : ℂ) :
      book M (D.drape (mask univ)) D.total τ t
        (play G V (mask (univ : Finset (Fin n × T))) + ζ • play G J (mask univ)) =
      D.viewAt M (n*τ) t ((∑ i, V i) + ζ • ∑ i, J i) := by
    have hu (j : Fin n) : (fun a : T => mask univ (j,a)) = mask univ := by
      funext a; simp [mask]
    unfold book
    simp only [leaf,drape,Pi.add_apply,Pi.smul_apply,play,hu,D.gates_one,Matrix.one_mul]
    simp only [feed,mask,mem_univ,ite_true,one_mul,one_smul]
    rw [row_const,← Matrix.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_neg]
    rfl
  simp_rw [he] at hd
  exact hd.unique (D.beam_line ..)

end Layout


end Embed

end Exciton
