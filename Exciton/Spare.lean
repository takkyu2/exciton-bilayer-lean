module

public import Exciton.ReadyCounts

/-! For every sector above or below the target, sufficiently many local moves point towards it. -/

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

omit [Fintype Z] [DecidableEq Z] in
theorem spare_down (hK : ∀ a, Fintype.card (D.piece a).X ≤ K) (hm : D.margin m p)
    (he : m ≤ n) (u : D.Config) (hu : u ∈ D.selected (n+1)) :
    Fintype.card T ≤ p*(K+1) * D.chances (n+1) n u := by
  rw [mul_assoc]
  refine hm.1.trans (Nat.mul_le_mul_left _ ?_)
  have ht := D.down_count hK n u
  rw [(mem_filter.mp hu).2] at ht
  omega

omit [Fintype Z] [DecidableEq Z] in
theorem spare_up (hK : ∀ a, Fintype.card (D.piece a).X ≤ K) (hm : D.margin m p)
    (he : n < m) (u : D.Config) (hu : u ∈ D.selected n) :
    Fintype.card T ≤ p*(K+1) * D.chances n (n+1) u := by
  rw [mul_assoc]
  refine hm.2.trans (Nat.mul_le_mul_left _ ?_)
  have ht := D.up_count hK n u
  rw [(mem_filter.mp hu).2] at ht
  omega

theorem cancel_choices {u v o c L V B : ℝ} (hV : 0 < V) (hc : 0 ≤ c)
    (hl : 0 ≤ L) (hb : 0 ≤ B)
    (hu : V*u ≤ L*o) (hv : (1+L*B*c)*o ≤ V * (B * (Real.exp (L*B*c)*v + c*u))) :
    u ≤ L*B*Real.exp (L*B*c)*v := by
  apply le_of_mul_le_mul_left _ hV
  have ha := mul_le_mul_of_nonneg_left hu (show 0 ≤ 1+L*B*c by positivity)
  have he := mul_le_mul_of_nonneg_left hv hl
  linarith only [ha,he]

end Layout

end Embed

end Exciton
