module

public import Exciton.FaultAction

/-! The moving counter transforms exactly the contact terms of the microscopic Hamiltonian. -/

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

omit [DecidableEq T] in
theorem act_time (s : Finset T) (u τ : ℝ) (l : ι → ℂ) (α : R → ι)
    (g : Net Z R) (t : ℝ) (f : ℝ → ℝ → ℝ) :
    actBy (u • D.faultsAt s) ((-τ) • D.taxed (change l α g) t f) =
      (-τ) • D.taxed (D.varied s u l α g) t f := by
  obtain ⟨L,hL⟩ := moving_linear (u • D.faultsAt s)
  rw [← hL,taxed,bare,map_smul,map_sub,map_add,map_smul,map_sum,hL,hL,
    act_trivial ((D.faults_energy s).smul_left _),act_trivial ((D.faults_field s f).smul_left _)]
  simp_rw [hL]
  rfl

omit [Fintype T] in
theorem varied_omit (hr : Routed D.label G g α)
    (hl : ∀ i ∉ incident G s, l i = 1)
    (u : ℝ) (i : ι) (hi : i ∉ incident G s) : D.varied s u l α g i = bundle α g 0 i := by
  rw [varied,change,hl i hi,one_smul]
  exact act_trivial ((D.faults_remote hr fun a ha he =>
    hi (in_incident.mpr ⟨a,ha,he⟩)).smul_left _)

def inflation (b r v : ℝ) := r * (Real.exp (2*(v*2)) * b)

omit [Fintype T] [Fintype ι] in
theorem varied_bound (hr : Routed D.label G g α) (hw : Bound α g b)
    (s : Finset T) (hu : |u| ≤ v) (hl : ∀ i, ‖l i‖ ≤ r₀) (i : ι) :
    ‖D.varied s u l α g i‖ ≤ inflation b r₀ v := by
  rw [varied,change,act_scale,norm_smul,inflation]
  exact mul_le_mul (hl i) (D.act_contact_norm hr hw s i hu) (norm_nonneg _)
    ((norm_nonneg _).trans (hl i))

end Layout

end Embed

end Exciton
