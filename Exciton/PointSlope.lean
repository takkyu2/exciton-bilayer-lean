module

public import Exciton.Pruning
public import Exciton.AxialTrace

/-! Exact derivative of a test current after the local change of phase. -/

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

def pointSlope (β t : ℝ) (m : ℕ) (G : Links T ι) (V : ι → Mat (Fock Z))
    (δ : ι → ℝ) (i : ι) :=
  D.beam (jab G V D.localQ δ i * sectionAt Z m m) β t (∑ j, V j)
    (∑ j, jab G V D.localQ (prune G δ i) j)

omit [DecidableEq ι] in
theorem point_deriv (h : D.Generator G V D.localQ) (δ : ι → ℝ)
    (β t : ℝ) (m : ℕ) (i : ι) :
    HasDerivAt (D.pointBook (sectionAt Z m m) β t G V δ i)
      (Complex.I * D.pointSlope β t m G V δ i) 0 := by
  have he := (((D.view_diff (jab G V D.localQ δ i * sectionAt Z m m)
    β t _).hasFDerivAt).restrictScalars ℝ).comp_hasDerivAt _ (D.prune_change h δ i)
  change HasDerivAt (fun s : ℝ => D.viewAt _ _ _ _)
    (D.beam _ _ _ _ _) 0 at he
  rw [D.rotate_zero,zero_smul,show ∀ B : Mat (Fock Z), actBy 0 B = B by
    intros; simp [actBy],map_smul,smul_eq_mul] at he
  simp_rw [← D.prune_current] at he
  exact he

def amperage (β t : ℝ) (m : ℕ) (G : Links T ι) (V : ι → Mat (Fock Z)) (δ : ι → ℝ) (s : ℝ) :=
  (((-β:ℝ):ℂ) * t * Complex.I * ∑ i, D.pointBook (sectionAt Z m m) β t G V δ i s).re

theorem first_flux (β t : ℝ) (m : ℕ) (G : Links T ι) (α : R → ι) (g : Net Z R)
    (δ : ι → ℝ) (s : ℝ) :
    HasDerivAt (fun r : ℝ => (D.fluxBook (sectionAt Z m m) β t G (bundle α g 0) δ r).re)
      (D.amperage β t m G (bundle α g 0) δ s) s :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (D.flux_derivative β t G α g δ s m)

omit [DecidableEq ι] in
theorem second_flux (h : D.Generator G V D.localQ) (δ : ι → ℝ) (β t : ℝ) (m : ℕ) :
    HasDerivAt (D.amperage β t m G V δ)
      (β * t * (∑ i, D.pointSlope β t m G V δ i).re) 0 := by
  have hh := (HasDerivAt.fun_sum (u:=univ) (fun i _ => D.point_deriv h δ β t m i)).const_mul
    (((-β:ℝ):ℂ)*t*Complex.I)
  rw [← Finset.mul_sum,← mul_assoc, mul_assoc _ Complex.I Complex.I,Complex.I_mul_I] at hh
  have he : ((-β:ℝ):ℂ)*t*(-1) = (β:ℂ)*t := by push_cast; ring
  rw [he] at hh
  have hf (x : ℂ) : β*t*x.re = Complex.reCLM ((β:ℂ)*t*x) := by simp
  rw [hf]
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ hh

end Layout


end Embed

end Exciton
