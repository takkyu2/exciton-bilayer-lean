module

public import Exciton.PatchCost
public import Exciton.PatchMass

/-! Operator upper envelope for the changed microscopic generator, retaining a defect penalty. -/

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

theorem exterior_same (G : Links T ι) (s : Finset T) (β t : ℝ) (f : ℝ → ℝ → ℝ)
    {V' : ι → Mat (Fock Z)} (hx : ∀ i ∉ incident G s, V i = V' i) :
    D.exterior G s V β t f = D.exterior G s V' β t f := by
  unfold exterior
  rw [sum_congr (s₁:=univ \ incident G s) (f:=V) rfl
    (g:=V') (fun i hi => hx i (mem_sdiff.mp hi).2)]

omit [Fintype T] [DecidableEq T] in
theorem faultsAt_ge (s : Finset T) : 0 ≤ D.faultsAt s :=
  sum_nonneg fun a _ => (D.base a).well.cut.flip.ge

theorem incident_order (α : R → ι) (g : Net Z R) (θ : R → ℝ)
    (hd : G.Degree d) (hb : 0 ≤ b) (hv : ∀ i, ‖V i‖ ≤ b)
    (hz : ∀ a i, a ∈ G.ends i → D.P a * V i * D.P a = 0)
    (hg : D.uniform γ) (h : Small γ b C t d) (he : 0 ≤ β)
    (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hν : 0 ≤ ν) (hf : BoundedShift f ν)
    (hx : ∀ i ∉ incident G s, V i = bundle α g θ i)
    : symmPart (D.thermal V β t) + Thermal.source Z f + (β*(γ/2)) • D.faultsAt s ≤
        D.exterior G s (bundle α g θ) β t f +
          (fieldCost K ν s + β*s.card*toll γ C t) • (1:Mat (Fock Z)) := by
  have hp := smul_le_smul_of_nonneg_left (D.patch_cost hd hb hv hz hg h s) he
  have ha := D.exterior_self G s (bundle_adj α g θ) β t f
  have heq := congrArg symmPart (D.exterior_split G s V β t f)
  rw [D.exterior_same G s β t f hx,symm_add,symm_add,symm_self ha,
    symm_self (show (D.fieldOut s f).IsHermitian from levels_adj _),symm_real] at heq
  refine (add_le_add (add_le_add le_rfl (D.move_field hK hν hf s).1) le_rfl).trans ?_
  rw [← add_assoc,heq]
  rw [smul_add,smul_smul,smul_smul] at hp
  exact le_trans (add_le_add le_rfl hp) (le_of_eq (by module))

end Layout

end Embed

end Exciton
