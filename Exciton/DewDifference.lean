module

public import Exciton.DewRadius

/-! Mixed differences of local heat traces with unrestricted complex boundary terms and cut insertions. -/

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

include h

theorem contact_bound (hv : D.Anchored G V F) (hG : G.Degree d)
    (hg : D.uniform γ) (hβ : 0 ≤ β)
    (hs : Small γ b C t d) (hm : Overlay D.label d M R₀)
    (he : 0 < ε) (hx : β*t^2 ≤ x) (ht : |t| ≤ dewRadius d γ b C x ε) (N : Mat (Fock Z)) :
    ‖mixed (fun I => D.partialTest G V F β t M N (F \ I)) F‖ ≤
      ε^F.card * (‖N‖ * Real.exp R₀) := by
  obtain ⟨J,hj,hp,hc⟩ := G.cover.packing (G.size hG) F
  let ρ := 2 / dew d γ b C x ε ^ ((2*d)^2)
  have hu := dew_pos d γ b C x he
  have hh := pow_le_one₀ hu.le (show dew d γ b C x ε ≤ 1 from min_le_left ..) (n:=(2*d)^2)
  have hρ : 1 < ρ := by
    unfold ρ
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have ht' := (le_div_iff₀' (zero_lt_one.trans hρ)).mp ht
  refine le_trans ?_ (dew_bill d hg.1 h.size C he hx hc (norm_nonneg N) R₀)
  refine mixed_restrict hj (D.partialTest G V F β t M N) ?_
  intro B hb hd
  refine (D.dew_trace h hv hG hp hd hg hβ hj hb hs hm hρ ht' N).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) (norm_nonneg _)) (by positivity))
  linarith [Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hj)]

end Layout

end Embed

end Exciton
