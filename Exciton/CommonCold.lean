module

public import Exciton.SeamPull

/-! Uniform low-temperature suppression of the total stiffness on arbitrary periodic island cells. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Tile

open Torus Magnet Cold Embed
open scoped ComplexOrder ComplexConjugate
variable {ι T : Type} [DecidableEq ι] [Fintype ι] [DecidableEq T] [Fintype T]
    {P N : ι → ℕ} [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
    {U h t : ℝ} {m n r k l p : ℕ} (D : Layout T (Point P) U)


open Cascade
variable {D} {β b γ τ ω : ℝ} {K L d : ℕ}

def fluxConstant (d M : ℕ) (B : ℝ) (K : ℕ) :=
  (d:ℝ) * (8*K*B+1) * (1944 * M)

theorem Tiling.flux_cold (A : Tiling D t) (hw : (D.first:ℝ) < ω * Fintype.card (Point P)) :
    ∃ W ε C : ℝ, 0 < W ∧ 0 < ε ∧ 0 ≤ C ∧
    ∀ (N : ι → ℕ) [∀ i, NeZero (N i)], ∀ L : ℕ, 1 ≤ L → (∀ i, 2*L+1 ≤ N i) →
    ∀ (m : ℕ) (h β : ℝ), |h| ≤ ε → W ≤ β → m ≤ Fintype.card (Box P N) →
      Interior ω (Fintype.card (Box P N)) m →
    ∀ r : ι → ℝ, (∀ i, |r i| ≤ 1) →
      |stiffness (repeatCell P N (weights D t h)) m U β r r| ≤
        C * (Fintype.card (Box P N):ℝ)^3 / 2^L := by
  have : Nonempty T := ⟨D.label 0⟩
  obtain ⟨p,hp⟩ := room D hw
  let d := incidenceBound P
  let γ := thresholdOf D.piece
  let K := maxIsland D.piece
  let b := 4*(d:ℝ)
  have hg : 0 < γ := threshold_pos D.piece
  have hb : 0 ≤ b := by unfold b; positivity
  obtain ⟨ε,W,hε,hW,hx⟩ := Layout.choose_span p K d (span (d+1)) hg hb
    (show 0 ≤ Layout.tipCap (span (d+1)) K b by unfold Layout.tipCap; positivity)
  refine ⟨W,min ε 1,fluxConstant (Fintype.card ι) (Fintype.card T) b K,hW,lt_min hε zero_lt_one,
    by unfold fluxConstant; positivity,?_⟩
  intro N _ L hL hn m h β hh hβ hm hm' r hr
  have hn' : 3 ≤ 2*L+1 := by omega
  have hN : ∀ i, 3 ≤ N i := fun i => hn'.trans (hn i)
  obtain ⟨n,τ,rfl,hs⟩ := hx h β (le_of_le_min_left hh) hβ
  let r' := scaled (fun i => P i*N i) r
  have hc := external D N
  have hd := cap D N
  have hey := light_potential D hn r'
  have ha := Layout.local_route (stack D N) hc hey hn'
  have hf := (stack D N).axial_bound hc.all (hc.cap hd) hb (hc.scale hd (fun r => by simp [loose]))
    (repeat_uniform D.piece Prod.fst (copies D N)) (repeat_size D.piece Prod.fst (copies D N))
    (hp N m hm'.1 hm'.2) hs (fun i => light_small D (scaled_le hr) (exampleEdge i))
    (Layout.local_patch hc hey) ha hm
  rw [stiffness_scaled _ hm,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),A.pull_curve hN]
  refine (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _)).trans ?_
  let V := Fintype.card (Box P N)
  have hv : Fintype.card (T × Point N) ≤ Fintype.card T * V := by
    rw [Fintype.card_prod]
    apply Nat.mul_le_mul_left
    unfold V
    rw [Tile.size]
    exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ (V:ℝ) * (1 * ((V:ℝ)*Fintype.card ι) * (8*K*b+1) * (1944 * (Fintype.card T*(V:ℝ)))) := by
      have ht := le_of_le_min_right hh
      have hk : (Fintype.card (Pairs (stack D N).label (loose D N)):ℝ) ≤ (V:ℝ)*Fintype.card ι :=
        by exact_mod_cast pairs_bound D (N:=N)
      have hv' : (Fintype.card (T × Point N):ℝ) ≤ Fintype.card T * (V:ℝ) := by exact_mod_cast hv
      gcongr
    _ = _ := by unfold fluxConstant V; ring


end Tile

end Exciton
