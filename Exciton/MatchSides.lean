module

public import Exciton.MatchDark

/-! A common multiple of the two period lattices, with bounded aspect ratio. -/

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

def multiplier (P : ι → ℕ) (a : ι) (q : ℕ) (i : ι) :=
  if i = a then P i else P i * (2*q)

instance (P : ι → ℕ) [∀ i, NeZero (P i)] (a : ι) (q : ℕ) [NeZero q] (i : ι) :
    NeZero (multiplier P a q i) := by
  unfold multiplier
  split <;> infer_instance

omit [Fintype ι] [∀ i, NeZero (P i)] [NeZero q] in
theorem common_side (P : ι → ℕ) (a : ι) (q l : ℕ) :
    (fun i => P i * (2*q*l)) = (fun i => period a q i * (multiplier P a q i * l)) := by
  funext i
  simp only [period,multiplier]
  split <;> ring

theorem common_dark (hp : 0 < p) (hpq : p < q) (ha : 2*p ≠ q)
    (hd : 2 ≤ Fintype.card ι) (hi : Fintype.card ι ≤ 3) (a : ι)
    (hv : 0 < v) (hvc : v ≤ insulatorCutoff q) (hu : 0 < U) (huc : U ≤ Cold.scale)
    (P : ι → ℕ) [∀ i, NeZero (P i)] :
    ∃ l₀ : ℕ, ∀ l ≥ l₀, ∀ [NeZero l],
      let S := fun i => P i * (2*q*l)
      let V := Fintype.card (Point S)
      ∃ m, m*q = V*p ∧ 0 < m ∧ m < V ∧ Dark a p q U v l S m := by
  obtain ⟨l₀,h⟩ := on_same_lattice hp hpq ha hd hi a hv hvc hu huc (∑ i, multiplier P a q i)
  refine ⟨l₀,fun l hl _ => h l hl (fun i => multiplier P a q i * l) _
    (fun i => Nat.le_mul_of_pos_left _ (NeZero.pos _)) (fun i =>
      Nat.mul_le_mul_right _ (single_le_sum (f:=multiplier P a q)
        (fun i _ => Nat.zero_le _) (mem_univ i))) (common_side P a q l)⟩

theorem enough_cells (a : ι) : N a ≤ Fintype.card (Point N) := by
  rw [card_point,← prod_erase_mul _ _ (mem_univ a)]
  exact Nat.le_mul_of_pos_left _ (prod_pos fun i _ => NeZero.pos _)


end Torus

end Exciton
