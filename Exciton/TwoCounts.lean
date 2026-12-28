module

public import Exciton.AssembledCone

/-! Upper estimates uniform in both displaced particle numbers. -/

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

theorem two_counts [Nonempty T] (hr : Routed D.label G g α)
    (hd : G.Degree d) (hb : 0 ≤ b) (hw : Bound α g b) (hg : D.uniform γ)
    (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hβ : 0 < β) (ht : |t| ≤ weakRadius p K γ b d) (hc : winter p K γ ≤ β)
    (hm : D.margin m p) (n k : ℕ) :
    massOf (sectionAt Z n k) (D.thermal (bundle α g 0) β t) ≤
      Real.exp (fare p K d β γ b t * (|(n:ℝ)-m|+|(k:ℝ)-m|)) * D.packet α g 0 m β t := by
  obtain ⟨hh,hs⟩ := count_window hg.1 hb ht hc
  have hp : 0 ≤ D.packet α g 0 m β t :=
    mass_ge (section_cut ..) (D.thermal_adj (bundle_adj α g 0) β t)
  have hq (j : ℕ) (hj : |(j:ℝ)-m| ≤ |(n:ℝ)-m|+|(k:ℝ)-m|) :
      D.packet α g 0 j β t ≤
        Real.exp (fare p K d β γ b t * (|(n:ℝ)-m|+|(k:ℝ)-m|)) * D.packet α g 0 m β t :=
    (D.packet_ratio hr 0 hd hb hw hg hh hK hβ hs hm j).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hj
        (fare_ge p K d hβ.le hg.1 b t))) hp)
  refine (D.sector_mean hr.proper α hβ.le t n k).trans ?_
  linarith only [hq n (le_add_of_nonneg_right (abs_nonneg _)),hq k (le_add_of_nonneg_left (abs_nonneg _))]

end Layout

end Embed

end Exciton
