module

public import Exciton.EncloseFixed
public import Exciton.FerryPhysical

/-! Exact canonical coefficients with the original, unnormalized traces of the two models. -/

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
variable {m k p : ℕ} {ν u : ℝ} {A : Mat (Fock Z)}

def coefficient (G : Links T ι) (V : ι → Mat (Fock Z)) (β t : ℝ) (m : ℕ)
    (N : Mat (Fock Z)) (F : Finset ι) (r : Finset T) :=
  (Fintype.card (Fock Z):ℂ) * D.markedSample G V β t F r
    (D.gain G V (β*t^2) Fᶜ) (N * sectionAt Z m m)

theorem canonical_decomposition (hr : Routed D.label G g α) (θ : R → ℝ)
    (β t : ℝ) (m : ℕ) (N : Mat (Fock Z)) :
    (exp (D.thermal (bundle α g θ) β t) * sectionAt Z m m * N).trace =
      ∑ F : Finset ι, ∑ r ∈ ((footprint G F)ᶜ).powerset,
        D.coefficient G (bundle α g θ) β t m N F r := by
  simp only [coefficient,← mul_sum,← D.all_marks hr θ,meanTrace]
  rw [mul_div_cancel₀ _ (by positivity),Matrix.trace_mul_comm _ N,Matrix.mul_assoc,
    (D.thermal_keep α g θ β t m).exp_left.eq]

theorem spin_nontrivial [Nonempty T] (hr : Routed D.label G g α)
    (hθ : D.Phases G g α θ δ ϕ) (hm : D.margin m p) (hu : 0 ≤ u) :
    1 ≤ D.spinZ m (D.network G g α δ ϕ) u := by
  rw [← D.gain_trace hr hθ]
  refine le_trans ?_ (Defect.mass_le (D.low_cut m) (show (0:Mat (Fock Z)).IsHermitian by simp)
    (Commute.zero_left _) (D.low_gain hr θ _ _)
    (compress_le (D.low_cut m) (D.gain_pos G (bundle_adj α g θ) hu _)))
  obtain ⟨v,h⟩ := D.attainable (D.margin_in hm).1 (D.margin_in hm).2
  have hn : (D.selected m).Nonempty := ⟨v,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  rw [massOf,exp_zero,Matrix.one_mul,low,trace_sum]
  simp only [spinUnit,D.units_trace,sum_const,nsmul_eq_mul,mul_one,Complex.natCast_re]
  exact_mod_cast card_pos.mpr hn

theorem no_marks (hr : Routed D.label G g α) (θ : R → ℝ)
    (β t : ℝ) (m : ℕ) (N : Mat (Fock Z)) :
    D.coefficient G (bundle α g θ) β t m N ∅ ∅ =
      (exp (D.gain G (bundle α g θ) (β*t^2) univ) * D.low m * N).trace := by
  have he : D.contactCore G (bundle α g θ) ∅ ∅ β t = 0 := by
    simp [contactCore,gain,footprint]
  simp only [coefficient,markedSample,Expansion.mixed_empty,he,zero_add,meanTrace,residueAt,
    D.cloud_empty,Matrix.one_mul,sdiff_empty,show footprint G ∅ = ∅ by simp [footprint],compl_empty]
  rw [mul_div_cancel₀ _ (by positivity),Matrix.mul_assoc N,section_equal,
    ← D.low_block,Matrix.trace_mul_comm _ N,Matrix.mul_assoc,(D.low_gain hr θ _ _).exp_left.eq]

end Embed.Layout

end Exciton
