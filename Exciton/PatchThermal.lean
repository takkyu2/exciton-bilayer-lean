module

public import Exciton.PatchOrder
public import Exciton.SoftCap

/-! Relative trace bound at a complex deformation, with optional penalties on the changed sites. -/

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

def tollPer (K : ℕ) (ν β γ C t : ℝ) := 4*K*ν + β*toll γ C t

def factor (K : ℕ) (ν β γ C t : ℝ) :=
  (4:ℝ)^K * Real.exp (tollPer K ν β γ C t)

theorem patch_thermal (hr : Routed D.label G g α) (θ : R → ℝ)
    (hd : G.Degree d) (hb : 0 ≤ b) (hv : ∀ i, ‖V i‖ ≤ b)
    (hz : ∀ a i, a ∈ G.ends i → D.P a * V i * D.P a = 0)
    (hg : D.uniform γ) (h : Small γ b C t d) (he : 0 ≤ β)
    (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hν : 0 ≤ ν) (hf : BoundedShift f ν)
    (hx : ∀ i ∉ incident G s, V i = bundle α g θ i)
    (hm : M.IsHermitian)
    (hm' : M ≤ symmPart (D.thermal V β t) + Thermal.source Z f + (β*(γ/2)) • D.faultsAt s) :
    (exp M).trace.re ≤ (factor K ν β γ C t)^s.card *
      (exp (D.thermal (bundle α g θ) β t + Thermal.source Z f)).trace.re := by
  have h₁ := D.incident_order α g θ hd hb hv hz hg h he hK hν hf hx
  refine (trace_upper hm (hm'.trans h₁)).trans ((mul_le_mul_of_nonneg_left
    (D.exterior_cap hr θ s β t hK hν hf) (Real.exp_pos _).le).trans_eq ?_)
  rw [factor,mul_pow,← Real.exp_nat_mul,← mul_assoc,← mul_assoc,mul_comm
    (Real.exp _),mul_assoc _ (Real.exp _) (Real.exp _),← Real.exp_add]
  congr 3
  unfold fieldCost tollPer
  ring

theorem patch_complex (hr : Routed D.label G g α) (θ : R → ℝ)
    (hd : G.Degree d) (hb : 0 ≤ b) (hv : ∀ i, ‖V i‖ ≤ b)
    (hz : ∀ a i, a ∈ G.ends i → D.P a * V i * D.P a = 0)
    (hg : D.uniform γ) (h : Small γ b C t d) (he : 0 ≤ β)
    (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hν : 0 ≤ ν) (hf : BoundedShift f ν)
    (hx : ∀ i ∉ incident G s, V i = bundle α g θ i) :
    (exp (symmPart (D.thermal V β t + Thermal.source Z f))).trace.re ≤
      (factor K ν β γ C t)^s.card *
      (exp (D.thermal (bundle α g θ) β t + Thermal.source Z f)).trace.re := by
  apply D.patch_thermal hr θ hd hb hv hz hg h he hK hν hf hx
  · simp [IsHermitian,symmPart,add_comm]
  rw [symm_add,symm_self (source_adj ..)]
  exact le_add_of_nonneg_right (smul_nonneg (mul_nonneg he (half_pos hg.1).le)
    (D.faultsAt_ge s))

end Layout

end Embed

end Exciton
