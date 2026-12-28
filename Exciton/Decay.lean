module

public import Exciton.Stiffness

/-! Exponential and epsilon estimates uniform in all aspect ratios in a fixed range. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
open Weak

open Filter Topology

theorem poly_exponential (C : ℝ) (k : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, C * (n:ℝ)^k / 2^n ≤ (3/4:ℝ)^n := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k (show (1:ℝ) < 3/2 by norm_num)).const_mul C
  rw [mul_zero] at h
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)))
  refine ⟨n₀,fun n hn => ?_⟩
  have h' := hn₀ n hn
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at h'
  rw [div_le_iff₀ (by positivity),← mul_pow]
  norm_num
  exact h'.le

theorem cubic {V d k : ℕ} (hv : 0 < V) (hk : k ≤ V*d) :
    (V:ℝ) * k * (k + 1 : ℝ) ≤ ((d:ℝ) + 1)^2 * (V:ℝ)^3 := by
  have h : k + 1 ≤ V * (d+1) := by rw [Nat.mul_add]; omega
  have h' : (k:ℝ) + 1 ≤ V * (d + 1 : ℝ) := by exact_mod_cast h
  calc
    _ ≤ (V:ℝ) * (V * (d+1:ℝ)) * (V * (d+1:ℝ)) := by gcongr; linarith
    _ = _ := by ring

variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]

variable {K n : ℕ} {h : ℝ}

def coefficient (P : ι → ℕ) (K : ℕ) (h : ℝ) :=
  324 * Expansion.radius (2 * incidenceBound P) * h * ((Fintype.card ι:ℝ)+1)^2 *
    (((∏ i, P i) * K ^ Fintype.card ι : ℕ) : ℝ) ^ 3

theorem decay_bound (hh : 0 ≤ h) (hk : ∀ i, N i ≤ K * n) :
    Fintype.card (Box P N) * responseBound (incidenceBound P) n (face P N).card h ≤
      coefficient P K h * (n:ℝ) ^ (Fintype.card ι * 3) / 2 ^ n := by
  let V := Fintype.card (Box P N)
  let d := Fintype.card ι
  let k := (face P N).card
  have h₁ : k ≤ V*d := by
    have ha := card_le_univ (face P N)
    rwa [Fintype.card_prod] at ha
  have h₂ : (V:ℝ) ≤ (((∏ i, P i) * K ^ d : ℕ) : ℝ) * (n:ℝ) ^ d := by
    have ha := prod_le_prod (s := univ) (fun i _ => hk i)
    rw [prod_const,card_univ,mul_pow] at ha
    unfold V
    rw [card_box]
    exact_mod_cast (Nat.mul_le_mul_left (∏ i, P i) ha).trans_eq (mul_assoc _ _ _).symm
  have h₃ := cubic (show 0 < V from Fintype.card_pos) h₁
  have h₄ : 0 ≤ 324 * Expansion.radius (2 * incidenceBound P) * h := by
    have := Expansion.radius_gt (2 * incidenceBound P)
    exact mul_nonneg (by linarith) hh
  rw [responseBound,← mul_div_assoc,coefficient]
  apply div_le_div_of_nonneg_right _ (by positivity)
  let z := 324 * Expansion.radius (2 * incidenceBound P) * h
  calc
    _ = z * ((V:ℝ) * k * (k + 1 : ℝ)) := by unfold z V k; ring
    _ ≤ z * (((d:ℝ)+1)^2 * (V:ℝ)^3) := mul_le_mul_of_nonneg_left h₃ h₄
    _ ≤ z * (((d:ℝ)+1)^2 * ((((∏ i, P i) * K ^ d : ℕ) : ℝ) * (n:ℝ)^d)^3) := by
      have hz : 0 ≤ z := h₄
      gcongr
    _ = _ := by rw [pow_mul]; unfold z d; ring

theorem stiffness_exponential (P : ι → ℕ) [∀ i, NeZero (P i)] (K : ℕ) (hh : 0 ≤ h) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (N : ι → ℕ) [∀ i, NeZero (N i)],
    (∀ i, n ≤ N i) → (∀ i, N i ≤ K*n) → (∀ i, 3 ≤ P i * N i) →
    ∀ w : Bond P N → ℝ, Crossing P N w h → ∀ m, m ≤ Fintype.card (Box P N) →
    ∀ U β : ℝ, 0 < β → allowed P β h →
    ∀ r s : ι → ℝ, (∀ i, |r i| ≤ 1) → (∀ i, |s i| ≤ 1) →
      |stiffness w m U β r s| ≤ (3/4 : ℝ)^n := by
  obtain ⟨n₀,h₀⟩ := poly_exponential (coefficient P K h) (Fintype.card ι * 3)
  refine ⟨n₀,?_⟩
  intro n hn N _ h₁ h₂ hL w hw m hm U β hb ha r s hr hs
  exact (box_stiffness hL hm U hw hh hb ha h₁ hr hs).trans ((decay_bound hh h₂).trans (h₀ n hn))

theorem stiffness_zero (P : ι → ℕ) [∀ i, NeZero (P i)] (K : ℕ) (hh : 0 ≤ h)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (N : ι → ℕ) [∀ i, NeZero (N i)],
    (∀ i, n ≤ N i) → (∀ i, N i ≤ K*n) → (∀ i, 3 ≤ P i * N i) →
    ∀ w : Bond P N → ℝ, Crossing P N w h → ∀ m, m ≤ Fintype.card (Box P N) →
    ∀ U β : ℝ, 0 < β → allowed P β h →
    ∀ r s : ι → ℝ, (∀ i, |r i| ≤ 1) → (∀ i, |s i| ≤ 1) →
      |stiffness w m U β r s| < ε := by
  obtain ⟨n₀,h₀⟩ := stiffness_exponential P K hh
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3/4:ℝ)) (by norm_num) (by norm_num)
  obtain ⟨n₁,h₁⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
  refine ⟨max n₀ n₁,?_⟩
  intro n hn N _ hn' hk hL w hw m hm U β hb ha r s hr hs
  exact (h₀ n (le_of_max_le_left hn) N hn' hk hL w hw m hm U β hb ha r s hr hs).trans_lt
    (h₁ n (le_of_max_le_right hn))

end Torus
end Exciton
