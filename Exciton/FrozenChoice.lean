module

public import Exciton.FrozenQuota

/-! Finding an occupied local level in a conditioned ensemble without discarding the cost of defects. -/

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

def ample (g : Net Z R) (α : R → ι) (m p K d : ℕ) (γ b β t : ℝ)
    (Q : Mat (Fock Z)) (n : ℕ) :=
  budgetFloor p K d γ b (β*t^2) n * D.packet α g 0 m β t ≤
    massOf (partAt m Q) (D.thermal (bundle α g 0) β t)

omit [DecidableEq T] in
theorem ample_later (hq : D.ample g α m p K d γ b β t Q n)
    (hβ : 0 < β) (hg : 0 < γ) (hk : n ≤ k) :
    D.ample g α m p K d γ b β t Q k := by
  have hp : 0 ≤ D.packet α g 0 m β t := mass_ge (section_cut ..) (D.thermal_adj (bundle_adj α g 0) _ _)
  exact le_trans (mul_le_mul_of_nonneg_right (floor_anti p K d b hg (by positivity) hk) hp) hq

namespace Budget
variable {D}
variable (q : D.Budget G α g m p K d γ b β t)
include q

theorem missed [Nonempty T] (h : D.Held (D.thermal (bundle α g 0) β t) Q s)
    (hc : affordable p K d γ b β t n) (a : T) :
    let A := D.thermal (bundle α g 0) β t
    2*mean A (partAt m Q) (1-D.P a) ≤
      budgetFloor p K d γ b (β*t^2) n * D.packet α g 0 m β t := by
  intro A
  have ha := D.thermal_adj (bundle_adj α g 0) β t
  have hb : 0 ≤ 3*b := by linarith [q.cap]
  have hw : Bound α g (3*b) := fun i => (q.bound i).trans (by linarith [q.cap])
  have hh := D.local_density q.route q.degree hb hw q.gap q.size q.temp q.small q.cold q.inside a
  have hf := restrict_mean ha (section_cut ..) h.cut (D.thermal_keep α g 0 β t m) h.stable
    (h.number m) (D.base a).well.cut.flip.ge
  have hp : 0 ≤ D.packet α g 0 m β t := mass_ge (section_cut ..) ha
  have he : 2*spotCost p K d β γ (3*b) t ≤ β*(γ/2)*budgetFloor p K d γ b (β*t^2) n := by
    refine le_trans ?_ hc
    have hβ := q.temp
    have hz : 0 ≤ 2*(2*((p:ℝ)*K))*reserveCost K d γ b (β*t^2) :=
      mul_nonneg (by positivity) (reserve_ge K d b q.gap.1 (by positivity))
    unfold floorCost
    linarith only [spot_le p K d γ b q.temp.le t,hz]
  apply le_of_mul_le_mul_left _ (mul_pos q.temp (half_pos q.gap.1))
  have hr := mul_le_mul_of_nonneg_left hf (mul_pos q.temp (half_pos q.gap.1)).le
  unfold A
  linarith only [hr,hh,mul_le_mul_of_nonneg_right he hp]

theorem choose_level [Nonempty T] (h : D.Held (D.thermal (bundle α g 0) β t) Q s)
    (hc : affordable p K d γ b β t n) (he : D.ample g α m p K d γ b β t Q n) (a : T) :
    ∃ i : D.Spin a, D.ample g α m p K d γ b β t (Q * D.unit a i i) (n+1) := by
  let A := D.thermal (bundle α g 0) β t
  have hp : 0 ≤ D.packet α g 0 m β t := mass_ge (section_cut ..) (D.thermal_adj (bundle_adj α g 0) _ _)
  have hβ := q.temp
  have hr : Fintype.card (D.Spin a) ≤ K+1 := by
    unfold Spin
    rw [band_card]
    have := (card_le_univ (D.piece a).left).trans (q.size a)
    omega
  have hj := mul_le_mul_of_nonneg_right
    (quota_choose p K (reserve_ge K d b q.gap.1 (show 0 ≤ β*t^2 by positivity)) n) hp
  have hf := q.missed h hc a
  dsimp only at hf
  rw [map_sub,mean_one _ (h.part m)] at hf
  have hh : 2*(K+1:ℝ)*(budgetFloor p K d γ b (β*t^2) (n+1)*D.packet α g 0 m β t) ≤
      2*mean A (partAt m Q) (D.P a) := by
    unfold ample at he
    unfold budgetFloor at he hf ⊢
    unfold A
    linarith only [he,hj,hf]
  rw [← D.unit_proj,map_sum] at hh
  by_contra! hn
  have hi (i : D.Spin a) (_ : i ∈ univ) :
      mean A (partAt m Q) (D.unit a i i) <
        budgetFloor p K d γ b (β*t^2) (n+1)*D.packet α g 0 m β t := by
    rw [mean_eq (h.part m) ((D.thermal_keep α g 0 β t m).mul_right h.stable),
      Matrix.mul_assoc,partAt,Matrix.mul_assoc (sectionAt Z m m)]
    exact lt_of_not_ge (hn i)
  have ht := sum_lt_sum_of_nonempty (s:=univ) ⟨D.baseConfig a,mem_univ _⟩ hi
  rw [sum_const,nsmul_eq_mul,card_univ] at ht
  have hl := ht.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast hr : (Fintype.card (D.Spin a):ℝ) ≤ K+1)
    (mul_nonneg (floor_pos ..).le hp))
  linarith only [hh,hl]

end Budget
end Layout

end Embed

end Exciton
