module

public import Exciton.PatchAway

/-! All changes incident to a patch cost at most a quadratic contact energy per island. -/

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

def faultsAt (s : Finset T) := ∑ a ∈ s, (1 - D.P a)

omit [Fintype T] [DecidableEq ι] in
theorem patch_guard (hd : G.Degree d) (hb : 0 ≤ b) (hv : ∀ i, ‖V i‖ ≤ b)
    (hz : ∀ a i, a ∈ G.ends i → D.P a * V i * D.P a = 0)
    (h : Small γ b C t d) (s : Finset T) :
    Guard (t • ∑ i ∈ incident G s, V i) ((γ/2) • D.faultsAt s +
      (s.card * toll γ C t) • (1:Mat (Fock Z))) := by
  let p (i : ι) := if G.l i ∈ s then G.l i else G.r i
  have hp : ∀ i ∈ incident G s, p i ∈ s := by
    intro i hi
    obtain ⟨a,ha,he⟩ := in_incident.mp hi
    simp [Links.ends] at he
    unfold p
    split
    · assumption
    rcases he with h'|h' <;> rw [h'] at ha
    · contradiction
    exact ha
  have hh (a : T) : ((incident G s).filter fun i => p i = a) ⊆ G.starAt a := by
    intro i hi
    rw [← (mem_filter.mp hi).2,G.in_star]
    unfold p
    split <;> simp [Links.ends]
  have ht := Guard.sum s (fun a _ => D.site_guard hd hb hv (hz a) h _ (hh a))
  rw [← Finset.smul_sum,sum_fiberwise_of_maps_to hp,sum_add_distrib,← Finset.smul_sum,
    sum_const,← Nat.cast_smul_eq_nsmul ℝ,smul_smul] at ht
  exact ht

omit [DecidableEq T] [Fintype T] in
theorem gapAt (hg : D.uniform γ) (s : Finset T) :
    γ • D.faultsAt s ≤ ∑ a ∈ s, D.A a := by
  rw [faultsAt,Finset.smul_sum]
  exact sum_le_sum fun a _ => ((D.piece a).lower hg.1 (hg.2 a)).gap

omit [DecidableEq ι] [Fintype T] in
theorem patch_cost (hd : G.Degree d) (hb : 0 ≤ b) (hv : ∀ i, ‖V i‖ ≤ b)
    (hz : ∀ a i, a ∈ G.ends i → D.P a * V i * D.P a = 0)
    (hg : D.uniform γ) (h : Small γ b C t d) (s : Finset T) :
    (γ/2) • D.faultsAt s ≤ symmPart (D.patch G s V t) +
      (s.card * toll γ C t) • (1:Mat (Fock Z)) := by
  have hm : (∑ a ∈ s, D.A a).IsHermitian := by
    rw [IsHermitian,conjTranspose_sum]
    exact sum_congr rfl fun a _ => (D.base a).well.adj.eq
  rw [patch,symm_add,symm_self hm]
  refine le_trans (le_of_eq ?_) (add_le_add (add_le_add (D.gapAt hg s)
    (D.patch_guard hd hb hv hz h s).lower) le_rfl)
  module

end Layout

end Embed

end Exciton
