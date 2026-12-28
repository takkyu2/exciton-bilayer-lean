module

public import Exciton.ShipLayout
public import Exciton.CubeLimit
public import Exciton.PatchCost
public import Exciton.MixedSplit

/-! Keep a finite set of microscopic contacts, omitting the isolated Hamiltonians on all other components. -/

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

open Ribbon
variable {J F I B : Finset ι} {g' : Net Z R}

open Expansion
variable {ρ : ℝ} {Y : Finset ι}


variable {ε : ℝ} {c₀ : ℕ} {Ω : Finset ι}

variable (h : Parts D.total (D.pairH G) (D.pairP G) V G.near (2*d) γ b)
variable {z : ι → ℂ} {R₀ : ℝ}

def thaw (G : Links T ι) (β : ℝ) (F : Finset ι) :=
  β • ∑ a ∈ (footprint G F)ᶜ, D.A a

def dropOutside (G : Links T ι) (V : ι → Mat (Fock Z)) (F B : Finset ι) (β t : ℝ) :=
  D.blend G V B β t + D.thaw G β F

omit [Fintype ι] [DecidableEq ι] in
theorem thaw_adj (G : Links T ι) (β : ℝ) (F : Finset ι) :
    (D.thaw G β F).IsHermitian := by
  apply IsHermitian.smul _ (by simp [IsSelfAdjoint])
  rw [IsHermitian,conjTranspose_sum]
  exact sum_congr rfl fun a _ => (D.base a).well.adj.eq

omit [DecidableEq ι] in
theorem thaw_patch (hF : ∀ i ∉ F, V i = 0) (β t : ℝ) (G : Links T ι) :
    D.thermal V β t + D.thaw G β F = (-β) • D.patch G (footprint G F) V t := by
  have hh : ∑ i ∈ incident G (footprint G F), V i = ∑ i, V i :=
    sum_subset (subset_univ _) fun i _ hi => hF i fun hi' => hi (included G F hi')
  rw [thermal,bare,total,← sum_add_sum_compl (footprint G F),thaw,patch,hh]
  module

omit [DecidableEq ι] in
theorem thaw_energy (hd : G.Degree d) (hg : D.uniform γ) (hb : 0 ≤ b)
    (hv : ∀ i, ‖V i‖ ≤ b) (hF : ∀ i ∉ F, V i = 0)
    (hz : ∀ a i, a ∈ G.ends i → D.P a * V i * D.P a = 0) (ht : Small γ b C t d)
    (hβ : 0 ≤ β) :
    symmPart (D.thermal V β t) + D.thaw G β F + (β*(γ/2)) • D.faultsAt (footprint G F) ≤
      ((footprint G F).card * (β*t^2*(γ/2*C^2))) • (1:Mat (Fock Z)) := by
  have hh := smul_le_smul_of_nonneg_left
    (D.patch_cost hd hb hv hz hg ht (footprint G F)) hβ
  rw [← symm_self (D.thaw_adj G β F),← symm_add,D.thaw_patch hF,symm_real]
  rw [toll,smul_smul] at hh
  refine le_trans (add_le_add le_rfl hh) (le_of_eq ?_)
  module

end Layout

end Embed

end Exciton
