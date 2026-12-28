module

public import Exciton.CanonicalTrial
public import Exciton.MeanDensity

/-! A uniform lower bound in each accessible canonical sector and the dimension budget. -/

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

def packet (α : R → ι) (g : Net Z R) (θ : R → ℝ) (m : ℕ) (β t : ℝ) :=
  massOf (sectionAt Z m m) (D.thermal (bundle α g θ) β t)

omit [DecidableEq T] in
theorem packet_eq (hg : Proper g) (θ : R → ℝ) (α : R → ι) (m : ℕ) (β t : ℝ) :
    D.packet α g θ m β t =
      Real.exp (β*D.offset) * Exciton.Z (D.assemble g t) m U β (D.twist θ) (-D.twist θ) := by
  rw [← D.partition_eq (α:=α) hg,partial_trace (slot_unit m)
    ((D.keep_total m).add_left ((Commute.sum_left _ _ _ fun i _ =>
      keep_bundle m α g θ i).smul_left t)),packet,section_equal]
  rfl

theorem packet_one (hr : Routed D.label G g α) (θ : R → ℝ)
    (hl : D.first ≤ m) (hu : m ≤ D.last) (β t : ℝ) :
    1 ≤ D.packet α g θ m β t := by
  obtain ⟨u,he⟩ := D.attainable hl hu
  have hs : Cut (D.spinUnit u u) := ⟨D.units_star _ _ _,by rw [D.spin_mul,ite_eq_left rfl]⟩
  have hp : D.spinUnit u u ≤ sectionAt Z m m :=
    sub_cut (section_cut Z m m) hs (by rw [section_equal,D.canonical_unit,ite_eq_left he])
  have ha := D.thermal_adj (bundle_adj α g θ) β t
  have ht := (peierls_zero ha hs (D.trial_zero hr θ u β t)).trans (mass_mono ha hp)
  rwa [spinUnit,D.units_trace,Complex.one_re] at ht

omit [DecidableEq T] [DecidableEq Z] in
theorem site_cap (hK : ∀ a, Fintype.card (D.piece a).X ≤ K) :
    Fintype.card Z ≤ Fintype.card T * K := by
  have he := Fintype.card_congr (Equiv.ofBijective D.atSite D.bijective)
  change Fintype.card (Σ a, (D.piece a).X) = Fintype.card Z at he
  rw [← he,Fintype.card_sigma]
  simpa using sum_le_sum (s:=univ) fun a _ => hK a

omit [DecidableEq T] [DecidableEq Z] in
theorem state_count (hK : ∀ a, Fintype.card (D.piece a).X ≤ K) :
    (Fintype.card (Fock Z) : ℝ) ≤ Real.exp (Fintype.card T * (2*K:ℝ)) := by
  refine (dimension Z).trans (Real.exp_le_exp.mpr ?_)
  have hh : (Fintype.card Z:ℝ) ≤ Fintype.card T * (K:ℝ) := by exact_mod_cast D.site_cap hK
  linarith

end Layout

end Embed

end Exciton
