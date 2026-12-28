module

public import Exciton.PassageDisk

/-! Local ordered amplitudes for an arbitrary region containing all hopping marks and excited islands. -/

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
variable {A : Type} {w p : A → ℝ} {Y : A → Mat (Fock Z)} {l : List A}
variable (h : Parts D.total (D.pairH G) (D.pairP G) V G.near (2*d) γ b)
open Passage

include h in
theorem ordered_bound (hv : D.Anchored G V F) (hG : G.Degree d)
    (hg : D.uniform γ) (hβ : 0 ≤ β)
    (hs : Small γ b C t d) (hm : Overlay D.label d M R₀)
    (he : 0 < ε) (hx : β*t^2 ≤ x) (ht : |t| ≤ dewRadius d γ b C x ε)
    (hw : ∀ a ∈ l, 0 ≤ w a) (hl : (l.map w).sum = 1)
    (hy : ∀ a ∈ l, Priced D.label d (Y a) (p a)) (N : Mat (Fock Z)) :
    ‖mixed (fun I => D.pathTest G V F β t M N l w Y (F \ I)) F‖ ≤
      ε^F.card * (‖N‖ * (l.map p).prod * Real.exp R₀) := by
  obtain ⟨J,hj,hp,hc⟩ := G.cover.packing (G.size hG) F
  let ρ := 2 / dew d γ b C x ε ^ ((2*d)^2)
  have hu := dew_pos d γ b C x he
  have hh := pow_le_one₀ hu.le (show dew d γ b C x ε ≤ 1 from min_le_left ..) (n:=(2*d)^2)
  have hρ : 1 < ρ := by
    unfold ρ
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have ht' := (le_div_iff₀' (zero_lt_one.trans hρ)).mp ht
  have hn := mul_nonneg (norm_nonneg N) (ticket_nonneg hy)
  refine le_trans ?_ (dew_bill d hg.1 h.size C he hx hc hn R₀)
  refine mixed_restrict hj (D.pathTest G V F β t M N l w Y) ?_
  intro B hb hd
  refine (D.path_disk h hv hG hp hd hg hβ hj hb hs hm hρ ht' hw hl hy N).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) hn) (by positivity))
  linarith [Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hj)]

def localChain (G : Links T ι) (V : ι → Mat (Fock Z)) (β t : ℝ)
    (s : Finset T) (F : Finset ι) (r : Finset T) (M N : Mat (Fock Z))
    (l : List A) (w : A → ℝ) (Y : A → Mat (Fock Z)) :=
  mixed (fun I => meanTrace (N * D.residueAt β (s \ footprint G F) r *
    chain l w Y (D.contactCore G V F I β t + M))) F

theorem local_bound (hr : Routed D.label G g α) (θ : R → ℝ) (hG : G.Degree d)
    (hg : D.uniform γ) (hb : 0 ≤ b) (hv : Bound α g b) (hβ : 0 ≤ β)
    (hm : Overlay D.label d M R₀) (he : 0 < ε) (hx : β*t^2 ≤ x)
    (ht : |t| ≤ allowedDew d γ b x ε) (hr' : Real.exp (-(β*γ)) ≤ ε)
    (hw : ∀ a ∈ l, 0 ≤ w a) (hl : (l.map w).sum = 1)
    (hy : ∀ a ∈ l, Priced D.label d (Y a) (p a)) (N : Mat (Fock Z))
    (s : Finset T) (F : Finset ι) (r : Finset T) :
    ‖D.localChain G (bundle α g θ) β t s F r M N l w Y‖ ≤
      ε^(F.card+r.card) * (‖N‖ * (l.map p).prod * Real.exp R₀) := by
  have hp : 0 < strength γ b d := by have := hg.1; unfold strength; positivity
  have hs : Small γ b (strength γ b d) t d := by
    refine ⟨hp,?_,(le_div_iff₀' hp).mp (ht.trans (min_le_left ..))⟩
    unfold strength
    have := hg.1
    field_simp
    linarith
  have h' := D.muted_parts (D.parts hr θ hG hg hb hv) Fᶜ
  let Q := D.residueAt β (s \ footprint G F) r
  have hq : ‖N * Q‖ ≤ ‖N‖ * ε^r.card :=
    (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left
      ((D.residue_bound hg hβ _ _).trans (pow_le_pow_left₀ (Real.exp_pos _).le hr' _)) (norm_nonneg _))
  have hz := D.ordered_bound h' (D.from_routed hr θ F) hG hg hβ hs hm he hx
    (ht.trans (min_le_right ..)) hw hl hy (N*Q)
  unfold localChain
  refine le_trans (le_of_eq (congrArg norm (mixed_congr (I:=F) ?_))) (hz.trans ?_)
  · intro I hi
    rw [pathTest,D.core_form _ _ hi]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hq (ticket_nonneg hy)) (Real.exp_pos _).le)
    (pow_nonneg he.le _)).trans_eq ?_
  rw [pow_add]
  ring

end Embed.Layout

end Exciton
