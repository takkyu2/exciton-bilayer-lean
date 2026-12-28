module

public import Exciton.FocusBill

/-! A common comparison disk for the physical system and for arbitrary bounded changes on prescribed contacts. -/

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
variable {J : Finset ι} {g' : Net Z R}

namespace Budget
variable {D}
variable (q : D.Budget G α g m p K d γ b β t)
include q

theorem exchange_path [Nonempty T] (hr : Routed D.label G g' α) (hw : Bound α g' b)
    (he : ∀ i ∉ J, bundle α g' θ i = bundle α g 0 i)
    (hj : J.card ≤ 2*d) (ht : |t| ≤ focusRadius d γ b) (hn : t ≠ 0) :
    Connects (D.thermal (bundle α g' θ) β t) (D.blend G (bundle α g' θ) J β t)
      (sectionAt Z m m) t (focusRadius d γ b)
      (focusCost p K d γ b (β*t^2) * D.packet α g 0 m β t) := by
  let h := D.parts hr θ q.degree q.gap q.cap hw
  obtain ⟨hu,hu',hu'',_⟩ := focus_room d q.gap.1 q.cap
  have ha : |t| ≤ focusRadius d γ b + focusRadius d γ b := ht.trans (le_add_of_nonneg_right hu.le)
  have hb := q.cap
  have hg := q.gap.1
  have hs := D.scale_guard h hj (ha.trans hu')
    ((mul_le_mul_of_nonneg_right ha (by positivity)).trans hu'') q.temp.le
  have hd : Commute (∑ i ∈ J, h.generator i) (sectionAt Z m m) := by
    rw [section_equal]
    exact Commute.sum_left _ _ _ fun i _ =>
      (h.well i).pivot_commutes (D.keep_pair G m i) (keep_bundle m α g' θ i)
  have hf : barrier Z m p K d β t γ b * sectionAt Z m m = 0 := by
    have hv := source_level (Z:=Z) m m (taxBoth m (fare p K d β γ (3*b) t + 1) 0)
    simpa [barrier,Through,taxBoth] using hv
  apply affine_path (D.thermal_keep α g' θ β t m) (D.blend_keep G (keep_bundle m α g' θ) J β t)
    hf hd hn ((mul_le_mul_of_nonneg_left (h.patch_norm hj) (add_nonneg hu.le hu.le)).trans hu'')
    hs (D.guard_ge q.temp.le hg hb _ _ _)
  intro M hm hle
  let V := mute J (bundle α g' θ)
  have hv (i : ι) : ‖V i‖ ≤ b := by
    unfold V mute
    split
    · simpa using hb
    exact bundle_norm hw θ _
  have hz (a : T) (i : ι) (hi : a ∈ G.ends i) : D.P a * V i * D.P a = 0 := by
    unfold V mute
    split
    · simp
    exact D.hop_free hr hi _
  have he' (i : ι) (hi : i ∉ incident G (footprint G J)) : V i = bundle α g 0 i := by
    have hx : i ∉ J := fun hi' => hi (included G J hi')
    unfold V mute; rw [ite_eq_right hx,he i hx]
  refine q.local_bill (foot_card G hj) hv hz he' hm (hle.trans ?_)
  rw [blend,add_right_comm _ _ (barrier Z m p K d β t γ b),symm_add,symm_add,
    symm_self (show (barrier Z m p K d β t γ b).IsHermitian from source_adj _ _),add_assoc (_ + _),add_assoc (_ + _)]
  exact add_le_add le_rfl (D.guard_limit q.temp.le q.gap q.cap (bundle_norm hw θ) hj _)

end Budget
end Layout

end Embed

end Exciton
