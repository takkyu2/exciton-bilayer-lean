module

public import Exciton.ShelfLayer

/-! A site variation of the extension is read in a single local gauge. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

open Grove Grove.Fan Torus Magnet Cold Embed Spread Fermi Virtual Coupled Desk
open Layout Thermal Ribbon Expansion Partitioned Clockwork Filter Topology
open scoped Kronecker ComplexConjugate ComplexOrder
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {N : Axis d → ℕ} [∀ i, NeZero (N i)]
    {U w : ℝ} {h : Wide s r} {hu : 0 < U} {hw : 0 < w}

open Reservoir
namespace Rime

open Boreas.Vortex Knots Torus.Trails
variable {a : Point N → ℝ} {ρ : Axis d → ℝ} {P : Axis d → ℕ}
    {k m : ℕ} {i j x y : Point N} {t v : Point N → ℝ} {A C : Edge N → ℝ}

variable {W : (Point N → ℝ) → ℝ} {c : ℝ}

namespace Coating
variable (coat : Coating W c)
include coat

theorem short_change (hg : chart P ρ a (inside j (3*k+4))) (ht : ∀ x, x ≠ j → t x = v x)
    (i : Point N) (hm : m < k) :
    Trails.transfer (block W i m) i m (angleBond P ρ v) -
      Trails.transfer (block W i m) i m (angleBond P ρ t) =
        block W i m (v+twice a)-block W i m (t+twice a) := by
  by_cases hi : Torus.distance i j ≤ k+2
  · have hr : chart P ρ a (inside i k) := by
      apply hg.restrict
      intro x hx
      simp only [inside,mem_filter,mem_univ,true_and] at hx ⊢
      have := Trails.tri j i x
      rw [Trails.flip j i] at this
      omega
    rw [local_read hr hm (coat.layers _ _),local_read hr hm (coat.layers _ _)]
  have he (x : Point N) (hx : Torus.distance i x ≤ k+2) : t x = v x :=
    ht x (by rintro rfl; omega)
  have h₁ := chart_same (i:=i) (m:=m) (A:=angleBond P ρ t) (C:=angleBond P ρ v) (by
    intro e hh
    have hf := (distance_step i e.1 e.2).1
    unfold angleBond
    rw [he e.1 (by omega),he (tip e) (by exact hf.trans (by omega))])
  have h₂ := (coat.layers i m).near (t+twice a) (v+twice a) (by
    intro x hx; simp only [Pi.add_apply,he x (by omega)])
  simp only [Trails.transfer,h₁,h₂,sub_self]

theorem resite (hg : chart P ρ a (inside j (3*k+4))) (ht : ∀ x, x ≠ j → t x = v x) :
    |remake W (angleBond P ρ v) - remake W (angleBond P ρ t) -
        (W (v+twice a)-W (t+twice a))| ≤ Fintype.card (Point N)*(3*fade k) := by
  rw [coat.exact_pile (v+twice a),coat.exact_pile (t+twice a)]
  unfold remake
  rw [add_sub_add_left_eq_sub,add_sub_add_left_eq_sub,← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun i _ => ?_
  unfold board pile
  rw [← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib]
  apply tail_bill
  · intro m hm
    rw [coat.short_change hg ht i hm,sub_self]
  intro m
  unfold Trails.transfer
  apply (abs_sub ..).trans
  apply (add_le_add (abs_sub ..) (abs_sub ..)).trans
  exact (add_le_add (add_le_add (coat.limits _ _ _) (coat.limits _ _ _))
    (add_le_add (coat.limits _ _ _) (coat.limits _ _ _))).trans_eq (by ring)

end Coating

end Rime

end Atlas
end Exciton
