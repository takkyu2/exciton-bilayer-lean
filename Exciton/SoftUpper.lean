module

public import Exciton.SpinPenalty
public import Exciton.BiasedSlot
public import Exciton.Peel

/-! Upper comparison of the unprojected canonical bilayer with a number-weighted spin trace. -/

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

theorem soft_upper (h : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ)
    (hd : G.Degree d) (hg : D.uniform γ) (hb : 0 ≤ b) (hw : Bound α g b)
    (hK : ∀ a, Fintype.card (D.piece a).X ≤ K) (m : ℕ)
    (ht : |t| ≤ hoppingRadius γ b d) (he : 0 ≤ β) (hν : 0 ≤ ν) :
    Real.exp (β * D.offset) * Exciton.Z (D.assemble g t) m U β (D.twist θ) (-(D.twist θ)) ≤
      Real.exp (β * (Fintype.card ι * remainder b γ (2*d) t)) *
        (defectCost K ν (β/2) γ ^ Fintype.card T *
          D.weighted m (D.network G g α δ ϕ) (β*t^2) ν) := by
  obtain ⟨hu,hr,_,hs⟩ := radius_le hg.1 hb ht
  let y := 1 - fraction b γ d (2*d) t
  have hy : 1/2 ≤ y := by unfold y; linarith
  have hl := D.force_mass h hg hK (mul_nonneg he (show 0 ≤ y by linarith))
    (mul_nonneg he (sq_nonneg t)) hν θ m univ
  rw [D.weighted_eq h hθ,card_univ] at hl
  refine (D.pressure h θ hd hg hb hw m hu hr he).2.trans
    (mul_le_mul_of_nonneg_left ((D.reduced_bias G α g θ m β t y ν).trans (hl.trans ?_))
      (Real.exp_pos _).le)
  have hm := mass_ge (D.force_cut univ) (D.biased_self G (bundle_adj α g θ) (β*y) (β*t^2) m ν)
  rw [D.weighted_eq h hθ] at hm
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (defectCost_pos _ _ _ _).le ?_ _) hm
  unfold defectCost
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (sub_le_sub_left (mul_le_mul_of_nonneg_right ?_ hg.1.le) _)) (by positivity))
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hy he

end Layout

end Embed

end Exciton
