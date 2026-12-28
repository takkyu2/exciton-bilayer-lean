module

public import Exciton.PatchThermal
public import Exciton.SourceInsertion

/-! A local perturbation estimate at the prescribed microscopic particle numbers. -/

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

omit [DecidableEq T] [DecidableEq ι] in
theorem thermal_section (hm : ∀ i, Commute (V i) (numberBlock Z m)) (β t : ℝ) :
    Commute (D.thermal V β t) (sectionAt Z m m) := by
  rw [section_equal]
  exact ((D.keep_total m).add_left
    ((Commute.sum_left _ _ _ fun i _ => hm i).smul_left t)).smul_left _

theorem patch_canonical [Nonempty T] (hr : Routed D.label G g α)
    (hd : G.Degree d) (hb : 0 ≤ b) (hw : Bound α g b) (hg : D.uniform γ)
    (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hβ : 0 < β) (ht : |t| ≤ weakRadius p K γ b d) (hc : winter p K γ ≤ β)
    (hm : D.margin m p)
    {b' : ℝ} (hb' : 0 ≤ b') (hv : ∀ i, ‖V i‖ ≤ b')
    (hz : ∀ a i, a ∈ G.ends i → D.P a * V i * D.P a = 0)
    (h : Small γ b' C t d)
    (hx : ∀ i ∉ incident G s, V i = bundle α g 0 i)
    (hs : ∀ i, Commute (V i) (numberBlock Z m)) (hW : Exciton.Bound W 1) :
    ‖(exp (D.thermal V β t) * sectionAt Z m m * W).trace‖ ≤
      9 * (factor K (fare p K d β γ b t + 1) β γ C t)^s.card * D.packet α g 0 m β t := by
  let ν := fare p K d β γ b t + 1
  have hn : 0 ≤ ν := add_nonneg (fare_ge _ _ _ hβ.le hg.1 _ _) zero_le_one
  have hf : BoundedShift (taxBoth m ν 0) ν := by simpa using taxBoth_shift m hn 0
  have hz' : taxBoth m ν 0 m m = 0 := by simp [taxBoth]
  have hi := source_insertion (D.thermal_section hs β t) hz' hW zero_le_one
  rw [one_mul] at hi
  refine (hi.trans (D.patch_complex hr 0 hd hb' hv hz hg h hβ.le hK hn hf hx)).trans ?_
  have hp : 0 ≤ factor K ν β γ C t := by unfold factor; positivity
  exact (mul_le_mul_of_nonneg_left (D.soft_cap hr hd hb hw hg hK hβ ht hc hm)
    (pow_nonneg hp s.card)).trans_eq (by dsimp only [ν]; ring)

end Layout

end Embed

end Exciton
