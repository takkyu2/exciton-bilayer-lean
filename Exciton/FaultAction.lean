module

public import Exciton.FaultComm
public import Exciton.LocalSimilarity

/-! Conjugation acts through the two endpoints even when many other islands are weighted. -/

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

omit [DecidableEq T] [Fintype T] in
theorem faults_norm (s : Finset T) : ‖D.faultsAt s‖ ≤ s.card := by
  refine (norm_sum_le ..).trans ((sum_le_sum fun i _ =>
    (D.base i).well.cut.flip.norm_le).trans_eq ?_)
  simp

omit [Fintype T] [Fintype ι] in
theorem act_contact (hr : Routed D.label G g α) (s : Finset T) (i : ι) (u : ℝ) :
    actBy (u • D.faultsAt s) (bundle α g 0 i) =
      actBy (u • D.faultsAt (s ∩ G.ends i)) (bundle α g 0 i) := by
  have he : D.faultsAt s = D.faultsAt (s ∩ G.ends i) + D.faultsAt (s \ G.ends i) := by
    unfold faultsAt
    exact (sum_inter_add_sum_sdiff _ _ _).symm
  rw [he,smul_add]
  apply act_extend
  · exact ((D.faults_commute _ _).smul_left _).smul_right _
  exact (D.faults_remote hr (fun _ ha => (mem_sdiff.mp ha).2)).smul_left _

omit [Fintype T] [Fintype ι] in
theorem act_contact_norm (hr : Routed D.label G g α) (hw : Bound α g b)
    (s : Finset T) (i : ι) (hu : |u| ≤ v) :
    ‖actBy (u • D.faultsAt s) (bundle α g 0 i)‖ ≤ Real.exp (2*(v*2)) * b := by
  have ht : (s ∩ G.ends i).card ≤ 2 := (card_le_card inter_subset_right).trans
    (by simp [Links.ends,G.proper i])
  rw [D.act_contact hr]
  apply act_bound _ (bundle_norm hw 0 _)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul hu ((D.faults_norm _).trans (by exact_mod_cast ht))
    (norm_nonneg _) ((abs_nonneg _).trans hu)

def change (p : ι → ℂ) (α : R → ι) (g : Net Z R) (i : ι) :=
  p i • bundle α g 0 i

def varied (s : Finset T) (u : ℝ) (p : ι → ℂ) (α : R → ι) (g : Net Z R) (i : ι) :=
  actBy (u • D.faultsAt s) (change p α g i)

omit [Fintype T] [Fintype ι] in
theorem varied_zero (hr : Routed D.label G g α) (s : Finset T) (u : ℝ) (p : ι → ℂ)
    (a : T) (i : ι) (hi : a ∈ G.ends i) :
    D.P a * D.varied s u p α g i * D.P a = 0 := by
  apply act_zero ((D.faults_proj s a).smul_left _)
  rw [change,Matrix.mul_smul,Matrix.smul_mul,D.hop_free hr hi 0,smul_zero]

end Layout

end Embed

end Exciton
