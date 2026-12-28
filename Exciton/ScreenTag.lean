module

public import Exciton.ScreenProbe

/-! Exact charges of the two phase variables on the full fermion Fock space. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed.Layout

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β x ε C ρ : ℝ}
    {G : Links T ι} {g : Net Z R} {α : R → ι} {θ : R → ℝ} {δ ϕ : ι → ℝ}
    {V : ι → Mat (Fock Z)} {s r : Finset T} {F I J B : Finset ι}
    {M N : Mat (Fock Z)} {R₀ : ℝ}
variable (D : Layout T Z U)
open Defect Coupled
variable {m n l : ℕ} {ξ z : ℂ}

def tagged (Z : Type) [Fintype Z] [DecidableEq Z] (m : ℕ) (z ψ : ℂ) :=
  Complex.exp (-z*((m:ℂ)-Fintype.card Z/2)) • exp
    (populationSource Z (z/2 + ψ*Complex.I) (z/2 - ψ*Complex.I))

def monomial (m : ℕ) (z ψ : ℂ) (k p : ℕ) :=
  Complex.exp (z*(((k:ℂ)+p)/2-m)) * Complex.exp (((k:ℂ)-p)*ψ*Complex.I)

theorem population_entries (Z : Type) [Fintype Z] [DecidableEq Z] (z w : ℂ) :
    populationSource Z z w =
      diagonal fun i : Fock Z =>
        z*i.1.card + w*i.2.card - (z+w)*Fintype.card Z/2 := by
  ext i j
  rw [populationSource,species_diag,species_diag]
  by_cases h : i = j <;> simp [h,kind]

theorem tag_entries (Z : Type) [Fintype Z] [DecidableEq Z] (m : ℕ) (z ψ : ℂ) :
    tagged Z m z ψ = diagonal fun i : Fock Z => monomial m z ψ i.1.card i.2.card := by
  rw [tagged,population_entries,exp_entries]
  ext i j
  rw [Matrix.smul_apply,diagonal_apply,diagonal_apply]
  split
  · rw [smul_eq_mul,monomial,← Complex.exp_add,← Complex.exp_add]
    congr 1
    ring
  rw [smul_zero]

theorem imbalance_sum {k p : ℕ} (hk : k < n) (hp : p < n) (m : ℕ) (z : ℂ) :
    ∑ j : Fin n, monomial m z (mesh n j) k p =
      if k=p then (n:ℂ)*Complex.exp (z*(k-m)) else 0 := by
  have he (j : Fin n) : monomial m z (mesh n j) k p =
      Complex.exp (z*(((k:ℂ)+p)/2-m)) * wave j ((k:ℝ)-p) := by
    simp [monomial,wave]
  simp only [he,← mul_sum,wave_sum hp hk]
  split
  next h =>
    subst p
    rw [show ((k:ℂ)+k)/2 = k by ring,mul_comm]
  rw [mul_zero]

end Embed.Layout

end Exciton
