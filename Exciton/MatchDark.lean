module

public import Exciton.MatchSpec
public import Exciton.PublicPlateau
public import Exciton.Metric

/-! Express the all-temperature estimate on the physical lattice in common units. -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
variable {K ρ : ι → ℝ} {ε : ℝ} {L : ℕ} {W : (Point N → ℝ) → ℝ}

open Plateau
variable {p q j n l : ℕ} [NeZero q] {a : ι}
variable {U v ω δ B c tol b β : ℝ}

theorem range_positive (a : ι) (q : ℕ) [NeZero q] (j : ℕ) :
    0 < physicalRange a q j := by
  have hh : 0 < ∑ i, period a q i :=
    (NeZero.pos (period a q a)).trans_le (single_le_sum (fun i _ => Nat.zero_le _) (mem_univ a))
  exact Nat.mul_pos (by omega) hh

theorem through_cells (a : ι) (q : ℕ) [NeZero q] (x y : Box (period a q) N)
    (h : physicalRange a q j ≤ distance x y) :
    j ≤ distance (cell (period a q) N x) (cell (period a q) N y) := by
  have hh : 0 < ∑ i, period a q i :=
    (NeZero.pos (period a q a)).trans_le (single_le_sum (fun i _ => Nat.zero_le _) (mem_univ a))
  exact Nat.le_of_add_le_add_right (Nat.le_of_mul_le_mul_right
    (h.trans (Spread.physical_le x y)) hh)

theorem on_same_lattice (hp : 0 < p) (hpq : p < q) (ha : 2*p ≠ q)
    (hd : 2 ≤ Fintype.card ι) (hi : Fintype.card ι ≤ 3) (a : ι)
    (hv : 0 < v) (hvc : v ≤ insulatorCutoff q) (hu : 0 < U) (huc : U ≤ Cold.scale)
    (K : ℕ) :
    ∃ l₀ : ℕ, ∀ l ≥ l₀, ∀ (N S : ι → ℕ) [∀ i, NeZero (N i)] [∀ i, NeZero (S i)],
      (∀ i, l ≤ N i) → (∀ i, N i ≤ K*l) → S = (fun i => period a q i * N i) →
      let V := Fintype.card (Point S)
      ∃ m, m*q = V*p ∧ 0 < m ∧ m < V ∧ Dark a p q U v l S m := by
  obtain ⟨_,_,ht,hs⟩ := insulation_proof.2 p q hp hpq ha hd hi a v U hv hvc hu huc
  obtain ⟨l₀,hl⟩ := hs K
  refine ⟨max 3 l₀,?_⟩
  intro l h N S iN iS hm hk he
  subst S
  obtain ⟨h3,hl'⟩ := max_le_iff.mp h
  obtain ⟨he,hp',hlt,hw,hg⟩ := ht N (fun i => h3.trans (hm i))
  refine ⟨filling p N,he,hp',hlt,hw,dispersion_proof ι _ _ _ _ hw,?_,hl l hl' N hm hk⟩
  intro β hβ x y k hx
  exact ((hg β hβ).1 x y).trans
    (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (through_cells a q x y hx)))


end Torus

end Exciton
