module

public import Exciton.CommonCold

/-! All positive temperatures with one fixed weak hopping threshold, for any interior tiling. -/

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


variable {D} {ω : ℝ}

theorem Tiling.total_all (A : Tiling D t) (hw : 0 < ω)
    (hu : (D.first:ℝ) < ω * Fintype.card (Point P)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (N : ι → ℕ) [∀ i, NeZero (N i)], (∀ i, 2*n+1 ≤ N i) → (∀ i, N i ≤ K*n) →
    ∀ (m : ℕ) (h β : ℝ), Interior ω (Fintype.card (Box P N)) m → |h| ≤ ε → 0 < β →
    ∀ r : ι → ℝ, (∀ i, |r i| ≤ 1) →
      |stiffness (repeatCell P N (weights D t h)) m U β r r| ≤ (3/4:ℝ)^n := by
  obtain ⟨W,δ,C,hW,hδ,hC,hc⟩ := A.flux_cold hu
  obtain ⟨ε,hε,he⟩ := A.high_window hw hu
  let η := Real.sqrt (ε/W)
  have hη : 0 < η := by unfold η; positivity
  refine ⟨min δ (min ε η),lt_min hδ (lt_min hε hη),?_⟩
  intro K
  let d := Fintype.card ι
  let B : ℝ := ((∏ i, P i) * K ^ d : ℕ)
  obtain ⟨n₀,h₀⟩ := poly_exponential (C * B^3) (d*3)
  obtain ⟨n₁,h₁⟩ := he K
  refine ⟨max 1 (max n₀ n₁),?_⟩
  intro n hn N _ hn' hk m h β hm hh hβ r hr
  have hl : 1 ≤ n := by omega
  rcases le_total W β with hb|hb
  · have hv : (Fintype.card (Box P N):ℝ) ≤ B * (n:ℝ)^d := by
      have ha := prod_le_prod (s:=univ) fun i _ => hk i
      rw [prod_const,card_univ,mul_pow] at ha
      rw [card_box]
      unfold B
      exact_mod_cast (Nat.mul_le_mul_left (∏ i, P i) ha).trans_eq (mul_assoc _ _ _).symm
    refine (hc N n hl hn' m h β (le_of_le_min_left hh) hb (hm.fits hw) hm r hr).trans
      (le_trans ?_ (h₀ n (by omega)))
    rw [pow_mul,mul_assoc C,← mul_pow]
    gcongr
  have ht := le_of_le_min_right hh
  have hs : β*h^2 ≤ ε := by
    have hh' := pow_le_pow_left₀ (abs_nonneg h) (le_of_le_min_right ht) 2
    rw [sq_abs,show η = Real.sqrt (ε/W) from rfl,Real.sq_sqrt (by positivity),
      le_div_iff₀ hW,mul_comm] at hh'
    exact (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans hh'
  have hN : ∀ i, 3 ≤ N i := fun i => by have := hn' i; omega
  exact (h₁ N hN m h β hm (le_of_le_min_left ht) hβ.le hs).2 hβ n (by omega)
    (fun i => by have := hn' i; omega) hk r r hr hr

include P in
theorem sparse_total (hu : 0 < U) (ht : 0 < t) (hp : ∀ i, 3 ≤ P i) (a : ι)
    (hw : 0 < ω) (hs : 1 < ω * Fintype.card (Point P)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (N : ι → ℕ) [∀ i, NeZero (N i)], (∀ i, 2*n+1 ≤ N i) → (∀ i, N i ≤ K*n) →
    ∀ (m : ℕ) (h β : ℝ), Interior ω (Fintype.card (Box P N)) m → |h| ≤ ε → 0 < β →
    ∀ r : ι → ℝ, (∀ i, |r i| ≤ 1) →
      |stiffness (repeatCell P N (sparse P a t h)) m U β r r| ≤ (3/4:ℝ)^n := by
  have he : ((sparsePlan hu ht (split_origin hp a)).first:ℝ) < ω * Fintype.card (Point P) := by
    rw [one,Nat.cast_one]
    exact hs
  have hh := (loneTile hu ht hp a).total_all hw he
  simp only [lone_weights hu ht hp a] at hh
  exact hh


end Tile

end Exciton
