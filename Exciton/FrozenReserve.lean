module

public import Exciton.FrozenRoom

/-! After reserving a bounded set of islands there is still room in both directions, apart from the usual defect term. -/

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

open Thermal
variable {u v τ : ℝ}
variable {C : ℝ}

variable {Q : Mat (Fock Z)}

def reserve (m k : ℕ) (s : Finset T) :=
  ∑ a ∈ univ \ s, D.movable m k a

omit [Fintype T] [DecidableEq T] in
theorem movable_le (a : T) (m k : ℕ) : D.movable m k a ≤ 1 := by
  refine le_trans ?_ (D.base a).well.cut.le
  rw [← D.unit_proj]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => (D.unit_cut a j).ge

theorem held_reserve [Nonempty T] (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (ha : M.IsHermitian) (h : D.Held M Q s) (hc : Commute M (sectionAt Z m m))
    (hm : D.margin m p) (hk : m = k+1 ∨ k = m+1)
    (hs : 2*(p*K)*s.card ≤ Fintype.card T) :
    Fintype.card T * massOf (partAt m Q) M ≤
      2*((p:ℝ)*K)*(mean M (partAt m Q) (D.reserve m k s) + D.bad m M) := by
  have hh := D.held_ready hK ha h hm hk
  have hb : mean M (partAt m Q) D.faults ≤ D.bad m M :=
    restrict_mean ha (section_cut ..) h.cut hc h.stable (h.number m) D.faults_ge
  have he : mean M (partAt m Q) (D.movableSum m k) ≤
      mean M (partAt m Q) (D.reserve m k s) + s.card * massOf (partAt m Q) M := by
    rw [movableSum,← sum_sdiff (f:=D.movable m k) (subset_univ s),map_add,reserve]
    apply add_le_add le_rfl
    rw [map_sum]
    refine (sum_le_sum fun a (_ : a ∈ s) => mean_mono ha (h.part m) (D.movable_le a m k)).trans ?_
    rw [mean_one M (h.part m),sum_const,nsmul_eq_mul]
  have ht := hh.trans (mul_le_mul_of_nonneg_left (add_le_add he hb) (by positivity))
  have hv := mul_le_mul_of_nonneg_right
    (show 2*((p:ℝ)*K)*s.card ≤ Fintype.card T from by exact_mod_cast hs)
      (mass_ge (h.part m) ha)
  linarith only [ht,hv]

end Layout

end Embed

end Exciton
