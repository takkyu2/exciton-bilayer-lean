module

public import Exciton.CubeLimit

/-! Canonical partition control on a polydisc, exponential only in the number of marked contacts. -/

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

open Expansion Cascade
variable {ρ : ℝ}

namespace Budget
variable {D}
variable (q : D.Budget G α g m p K d γ b β t)
include q

theorem cube_disc [Nonempty T] (hr : Routed D.label G g' α) (hw : Bound α g' b)
    (he : ∀ i ∉ F, bundle α g' θ i = bundle α g 0 i)
    (hp : Packed G.near J) (hd : Disjoint B J) (hj : J ⊆ F) (hb : B ⊆ F)
    (hρ : 1 ≤ ρ) (ht : ρ*|t| ≤ focusRadius d γ b) :
    Disc (fun I => D.blend G (bundle α g' θ) (B ∪ (J \ I)) β t)
      (sectionAt Z m m) J ρ F.card (cubeCost p K d γ b (β*t^2)^F.card * 9 *
        D.packet α g 0 m β t) := by
  let h := D.parts hr θ q.degree q.gap q.cap hw
  let h' := D.muted_parts h B
  let W := barrier Z m p K d β t γ b
  have hf : W * sectionAt Z m m = 0 := by
    have hv := source_level (Z:=Z) m m (taxBoth m (fare p K d β γ (3*b) t + 1) 0)
    simpa [W,barrier,Through,taxBoth] using hv
  refine ⟨⟨D.cubeGen h' J β t W (D.gain G (bundle α g' θ) (β*t^2) B),
    (fun z => -D.rotorSum h' J t z),D.cube_diff h' J β t W _,fun x i => (D.rotor_diff h' J t x i).neg,
    fun I hi => D.cube_heat h hp hd hi β t hf (keep_bundle m α g' θ),?_⟩⟩
  intro z hz
  have ht' := (le_mul_of_one_le_left (abs_nonneg t) hρ).trans ht
  have hz' (i) (hi : i ∈ J) := (mul_le_mul_of_nonneg_right (hz i hi) (abs_nonneg t)).trans ht
  refine ⟨?_,by rw [norm_neg]; exact (D.rotor_bound h' hz').trans (Nat.cast_le.mpr (card_le_card hj))⟩
  let V := mute J (mute B (bundle α g' θ))
  have hv (i) : ‖V i‖ ≤ b := (D.muted_parts h' J).bounded i
  have hz₀ (a : T) (i : ι) (hi : a ∈ G.ends i) : D.P a * V i * D.P a = 0 := by
    unfold V mute
    split
    · simp
    split
    · simp
    exact D.hop_free hr hi _
  have he' (i : ι) (hi : i ∉ incident G (footprint G F)) : V i = bundle α g 0 i := by
    have hx : i ∉ F := fun hi' => hi (included G F hi')
    have h₁ : i ∉ J := fun hu => hx (hj hu)
    have h₂ : i ∉ B := fun hu => hx (hb hu)
    simp [V,mute,h₁,h₂,he i hx]
  have hF : (footprint G F).card ≤ 2*F.card := by
    refine (card_biUnion_le ..).trans ?_
    simp [Links.ends,G.proper,mul_comm]
  have hh := D.cube_limit h hp hd q.gap ht' q.temp.le hz' hj hb
    (show W.IsHermitian from source_adj ..)
  refine (q.flexible_bill hF hv hz₀ he' (by simp [IsHermitian,symmPart,add_comm]) hh).trans_eq ?_
  rw [cubeCost,mul_pow,← pow_mul,Real.exp_nat_mul]

end Budget
end Layout

end Embed

end Exciton
