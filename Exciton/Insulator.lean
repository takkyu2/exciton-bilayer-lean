module

public import Exciton.LowPlateau
public import Exciton.Decay

/-! All positive temperatures for a single nearest-neighbour hopping pattern and a single pair of strengths. Bounds are uniform even under simultaneous cooling and volume growth. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Orbital Weak Torus Torus.Plateau
variable {ι : Type} [DecidableEq ι] [Fintype ι] {p q : ℕ} [NeZero q]
    {N : ι → ℕ} [∀ i, NeZero (N i)] {h U β : ℝ} {z : Source}

theorem cluster_all (a : ι) (hp : 0 < p) (hpq : p < q) (ha : 2*p ≠ q)
    (hL : ∀ i, 3 ≤ N i) (hi : Fintype.card ι ≤ 3)
    (hh : 0 ≤ h) (hh' : h ≤ cutoff q) (hu : |U| ≤ scale) (hb : 0 ≤ β)
    (x y : Box (period a q) N) :
    ‖G (array a p q N h) (filling p N) U β 0 x y‖ ≤
      512 / 2^distance (cell (period a q) N x) (cell (period a q) N y) := by
  rcases le_total β (threshold q) with ht|ht
  · apply (cluster a hpq ha hL U 2 hh (overlap_window a hi hh hh' hb ht) 0 x y).trans
    gcongr
    norm_num
  have hs : |h| ≤ scale := by rw [abs_of_nonneg hh]; exact hh'.trans (cutoff_le q)
  apply (cold_cluster a hp hpq ha hL hi hs hu ht x y).trans
  gcongr
  norm_num

def coldFactor (P : ι → ℕ) (K : ℕ) :=
  6 * ((((∏ i, P i) * K^Fintype.card ι : ℕ) : ℝ))^2

theorem box_finite {P : ι → ℕ} [∀ i, NeZero (P i)] {K n : ℕ}
    (hN : ∀ i, N i ≤ K*n) :
    6 * (Fintype.card (Box P N) : ℝ)^2 / 4^n ≤
      coldFactor P K * (n:ℝ)^(Fintype.card ι * 2) / 2^n := by
  have he := prod_le_prod (s := univ) fun i _ => hN i
  rw [prod_const,card_univ,mul_pow] at he
  have hg : (Fintype.card (Box P N) : ℝ) ≤
      ((((∏ i, P i) * K^Fintype.card ι : ℕ) : ℝ)) * (n:ℝ)^Fintype.card ι := by
    rw [card_box]
    exact_mod_cast (Nat.mul_le_mul_left (∏ i, P i) he).trans_eq (mul_assoc _ _ _).symm
  rw [coldFactor,pow_mul,mul_assoc,← mul_pow]
  gcongr
  norm_num

theorem stiffness_all (a : ι) (hp : 0 < p) (hpq : p < q) (ha : 2*p ≠ q)
    (hi : Fintype.card ι ≤ 3) (K : ℕ) (hh : 0 ≤ h) (hh' : h ≤ cutoff q) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (N : ι → ℕ) [∀ i, NeZero (N i)],
    (∀ i, n ≤ N i) → (∀ i, N i ≤ K*n) →
    ∀ U β : ℝ, |U| ≤ scale → 0 < β →
    ∀ r s : ι → ℝ, (∀ i, |r i| ≤ 1) → (∀ i, |s i| ≤ 1) →
      |stiffness (repeatCell _ N (pattern a p q 2 h)) (filling p N) U β r s| ≤
        (3/4:ℝ)^n := by
  obtain ⟨m,hm⟩ := stiffness_exponential (period a q) K hh
  obtain ⟨k,hk⟩ := poly_exponential (coldFactor (period a q) K) (Fintype.card ι * 2)
  refine ⟨max 3 (max m k),?_⟩
  intro n hn N _ hn' hK U β hu hb r s hr hs
  have hL (i) := (le_of_max_le_left hn).trans (hn' i)
  have h₀ := le_of_max_le_right hn
  rcases le_total β (threshold q) with ht|ht
  · exact hm n (le_of_max_le_left h₀) N hn' hK
      (fun i => (hL i).trans (Nat.le_mul_of_pos_left _ (NeZero.pos _)))
      _ ((boundary_weak a ha 2 h).cross hh) _ (filling_lt a hpq N).le U β hb
      (overlap_window a hi hh hh' hb.le ht) r s hr hs
  have hw : |h| ≤ scale := by rw [abs_of_nonneg hh]; exact hh'.trans (cutoff_le q)
  exact (cold_stiffness a hp hpq ha hL hi hw hu ht hn' hr hs).trans
    ((box_finite hK).trans (hk n (le_of_max_le_right h₀)))

theorem stiffness_vanishes (a : ι) (hp : 0 < p) (hpq : p < q) (ha : 2*p ≠ q)
    (hi : Fintype.card ι ≤ 3) (K : ℕ) (hh : 0 ≤ h) (hh' : h ≤ cutoff q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (N : ι → ℕ) [∀ i, NeZero (N i)],
    (∀ i, n ≤ N i) → (∀ i, N i ≤ K*n) →
    ∀ U β : ℝ, |U| ≤ scale → 0 < β →
    ∀ r s : ι → ℝ, (∀ i, |r i| ≤ 1) → (∀ i, |s i| ≤ 1) →
      |stiffness (repeatCell _ N (pattern a p q 2 h)) (filling p N) U β r s| < ε := by
  obtain ⟨m,hm⟩ := stiffness_all a hp hpq ha hi K hh hh'
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3/4:ℝ)) (by norm_num) (by norm_num)
  obtain ⟨k,hk⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
  exact ⟨max m k,fun n hn N _ hn' hK U β hu hb r s hr hs =>
    (hm n (le_of_max_le_left hn) N hn' hK U β hu hb r s hr hs).trans_lt (hk n (le_of_max_le_right hn))⟩

end Exciton.Cold
