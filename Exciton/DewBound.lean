module

public import Exciton.DewReturn
public import Exciton.CountWindow

/-! The local microscopic correction pays a small factor per marked contact and per thermally excited island. -/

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

theorem marks_bound (hr : Routed D.label G g α) (θ : R → ℝ) (hG : G.Degree d)
    (hg : D.uniform γ) (hb : 0 ≤ b) (hw : Bound α g b) (hβ : 0 ≤ β)
    (hs : Small γ b C t d) (hm : Overlay D.label d M R₀)
    (he : 0 < ε) (hx : β*t^2 ≤ x) (ht : |t| ≤ dewRadius d γ b C x ε)
    (N : Mat (Fock Z)) (F : Finset ι) (r₀ : Finset T) :
    ‖D.markedSample G (bundle α g θ) β t F r₀ M N‖ ≤
      ε^F.card * (‖N‖ * Real.exp (-(β*γ))^r₀.card * Real.exp R₀) := by
  have h := D.muted_parts (D.parts hr θ hG hg hb hw) Fᶜ
  have hz := D.contact_bound h (D.from_routed hr θ F) hG hg hβ hs hm he hx ht
    (N*D.residueAt β (footprint G F)ᶜ r₀)
  unfold markedSample
  refine le_trans (le_of_eq (congrArg norm (mixed_congr (I:=F) ?_)))
    (hz.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (D.residue_bound hg hβ _ _) (norm_nonneg _)))
        (Real.exp_pos _).le) (by positivity)))
  intro I hi
  rw [partialTest,D.core_form _ _ hi]

def allowedDew (d : ℕ) (γ b x ε : ℝ) :=
  min (1 / strength γ b d) (dewRadius d γ b (strength γ b d) x ε)

theorem allowed_pos (d : ℕ) (hg : 0 < γ) (hb : 0 ≤ b) (x : ℝ) (he : 0 < ε) :
    0 < allowedDew d γ b x ε :=
  lt_min (by unfold strength; positivity) (dewRadius_pos d hg hb _ x he)

theorem marked_thermal (hr : Routed D.label G g α) (θ : R → ℝ) (hG : G.Degree d)
    (hg : D.uniform γ) (hb : 0 ≤ b) (hw : Bound α g b) (hβ : 0 ≤ β)
    (hm : Overlay D.label d M R₀) (he : 0 < ε) (hx : β*t^2 ≤ x)
    (ht : |t| ≤ allowedDew d γ b x ε) (hl : Real.exp (-(β*γ)) ≤ ε)
    (N : Mat (Fock Z)) (F : Finset ι) (r₀ : Finset T) :
    ‖D.markedSample G (bundle α g θ) β t F r₀ M N‖ ≤
      ε^(F.card+r₀.card) * (‖N‖ * Real.exp R₀) := by
  have hp : 0 < strength γ b d := by have := hg.1; unfold strength; positivity
  have hs : Small γ b (strength γ b d) t d := by
    refine ⟨hp,?_,(le_div_iff₀' hp).mp (ht.trans (min_le_left ..))⟩
    unfold strength
    have := hg.1
    field_simp
    linarith
  refine (D.marks_bound hr θ hG hg hb hw hβ hs hm he hx (ht.trans (min_le_right ..))
    N F r₀).trans ?_
  rw [pow_add,show ε^F.card * ε^r₀.card * (‖N‖ * Real.exp R₀) =
    ε^F.card * (‖N‖ * ε^r₀.card * Real.exp R₀) by ring]
  gcongr

end Layout

end Embed

end Exciton
