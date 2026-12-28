module

public import Exciton.ReservoirEntry

/-! Spin one-half bond in the occupation basis. Both the longitudinal term and the swap are retained. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Reservoir

open Filter Topology
variable {t u r s b c B a F L H K ε : ℝ} {n m k : ℕ} {z w : ℂ}

open Coupled Virtual
open scoped ComplexOrder ComplexConjugate
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E]
  {A : Mat X} {i j : X}

def exchangeAt (i j : X) (p : Finset X) := p.map (Equiv.swap i j).toEmbedding
def opposite (i j : X) (p : Finset X) := ¬ (i ∈ p ↔ j ∈ p)

omit [Fintype X] in
theorem exchange_twice (i j : X) (p : Finset X) :
    exchangeAt i j (exchangeAt i j p) = p := by
  ext x
  simp [exchangeAt]

theorem exchange_compl (i j : X) (p : Finset X) :
    exchangeAt i j pᶜ = (exchangeAt i j p)ᶜ := by
  ext x
  simp [exchangeAt]

@[simp] theorem opposite_compl (i j : X) (p : Finset X) :
    opposite i j pᶜ ↔ opposite i j p := by simp [opposite]; tauto

omit [Fintype X] in
@[simp] theorem opposite_exchange (i j : X) (p : Finset X) :
    opposite i j (exchangeAt i j p) ↔ opposite i j p := by simp [opposite,exchangeAt,iff_comm]

open Classical in
def link (i j : X) : Mat (Finset X) := Matrix.of fun p q =>
  if opposite i j p then (if p=q then 1 else 0) + (if exchangeAt i j p=q then 1 else 0) else 0

omit [Fintype X] in
theorem link_nonneg (i j : X) (p q : Finset X) : 0 ≤ link i j p q := by
  classical
  simp only [link,of_apply]
  split_ifs <;> norm_num

theorem link_flip (i j : X) (p q : Finset X) : link i j pᶜ qᶜ = link i j p q := by
  classical
  simp [link,exchange_compl]

omit [Fintype X] in
theorem link_comm (i j : X) (p q : Finset X) (h : link i j p q ≠ 0) : p.card = q.card := by
  classical
  by_cases he : p = q
  · exact congrArg _ he
  by_cases hh : exchangeAt i j p = q
  · rw [← hh,exchangeAt,card_map]
  simp [link,he,hh] at h

omit [Fintype X] in
theorem link_symm (i j : X) (p q : Finset X) : link i j p q = link i j q p := by
  classical
  by_cases h : p=q
  · rw [h]
  have he : exchangeAt i j p = q ↔ exchangeAt i j q = p := by
    constructor
    · rintro rfl
      rw [exchange_twice]
    intro he
    rw [← he,exchange_twice]
  by_cases hk : exchangeAt i j p=q
  · subst q
    simp [link,exchange_twice,Ne.symm h,h]
  simp [link,h,Ne.symm h,hk,mt he.mpr hk]

theorem link_bound (i j : X) : Bound (link i j) 2 := by
  classical
  have hr (p : Finset X) : ∑ q, ‖link i j p q‖ ≤ 2 := by
    by_cases h : opposite i j p
    · simp only [link,of_apply,ite_eq_left h]
      apply (sum_le_sum (fun q _ => norm_add_le ..)).trans
      rw [sum_add_distrib]
      norm_num [apply_ite norm]
    simp [link,h]
  exact ⟨hr,fun q => by simpa only [link_symm i j q] using hr q⟩

end Reservoir

end Exciton
