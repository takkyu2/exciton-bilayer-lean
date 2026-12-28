module

public import Exciton.PairCost
public import Exciton.LowPlateau

/-! Same two hoppings, repulsion, torus and canonical sector. Only the set of strong bonds changes. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Tile

open Torus Torus.Plateau Cold
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {p q : ℕ} [NeZero q] {U h : ℝ}

theorem compare_jumps (hp : 0 < p) (hpq : p < q) (ha : 2*p ≠ q)
    (hi : Fintype.card ι ≤ 3) (a : ι) (hu : 0 < U) (hu' : U ≤ scale) :
    ∃ ν C ε : ℝ, 0 < ν ∧ 0 < C ∧ 0 < ε ∧ ε ≤ cutoff q ∧
    ∀ h : ℝ, 0 < h → h ≤ ε →
    ∀ (N : ι → ℕ) [∀ i, NeZero (N i)], (∀ i, 3 ≤ N i) →
      let S := counts a q N
      let P := width ι q
      let m := filling p S
      let V := Fintype.card (Box P N)
      let w := sparse P a 2 h
      let B := grid (repeatCell P N w)
      TwoValues w 2 h ∧ m*q = V*p ∧ 0 < m ∧ m < V ∧
        98/25 ≤ pairJump (array a p q S h) m U ∧
        |pairJump B m U| ≤ 2*C*h^2 ∧ 2*C*h^2 < 1 ∧
        (∀ n r, n ≤ V → r ≤ V → OneParticle m n r → ν ≤ centeredCost B m n r U) := by
  obtain ⟨ν,C,ε,hν,hC,hε,h⟩ := one_window hu (show (0:ℝ) < 2 by norm_num)
    (size_min q) a (depth_pos q) (sufficient a q)
  refine ⟨ν,C,min (min ε (1/(1+2*C))) (cutoff q),
    hν,hC,lt_min (lt_min hε (by positivity)) (cutoff_pos q),min_le_right _ _,?_⟩
  intro x hx he N _ hn S P m V w B
  have hb := le_of_le_min_left he
  have ht := (le_of_le_min_right he).trans (cutoff_le q)
  have hw : |x| ≤ scale := (abs_of_pos hx).trans_le ht
  have hh := h N hn x ((abs_of_pos hx).trans_le (le_of_le_min_left hb))
  have hm : m*q = V*p := by
    rw [show V = Fintype.card (Box (period a q) S) from (same_volume a q N).symm]
    exact filling_eq a p q S
  have hv : 4*q ≤ V := by
    rw [show V = Fintype.card (Point N) * Fintype.card (Point P) from size N]
    exact (volume_min a q).trans (Nat.le_mul_of_pos_left _ Fintype.card_pos)
  obtain ⟨hm',h₀,h₁,h₂⟩ := interior_three hv hp hpq hm
  have hmV := filling_lt a hpq S
  rw [show Fintype.card (Box (period a q) S) = V from same_volume a q N] at hmV
  exact ⟨sparse_two (size_min q) a hx (ht.trans_lt (by norm_num [scale])),hm,hm',hmV,
    plateau_jump a hp hpq ha (enlarge a q hn) hi hw ((abs_of_pos hu).trans_le hu'),
    adjacent hm' ((hh m h₀).2.1 _ h₂) ((hh m h₀).2.1 _ h₁),
    narrow hC hx (le_of_le_min_right hb),(hh m h₀).1⟩


end Tile

end Exciton
