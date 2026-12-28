module

public import Exciton.PoleSylvester
public import Exciton.PoleEnergy

/-! Existence and sharp Hilbert–Schmidt bounds for the one-body energy denominator. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Fermi

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {X I J E : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype E] {g : Net X E} {L : Finset X}
    {x y z : X} {U t b γ a : ℝ} {A B C P : Mat I} {K M N : Mat (Finset X)} {H : Mat (Fock X)}

open Thermal
variable {m n k : ℕ} {D : Mat (Fock X)}

variable {Y R : Type} [Fintype Y] [DecidableEq Y] [Fintype R]
    {f : Net Y R} {O' : Finset Y} {C B' : Matrix X Y ℂ} {Q : Mat (Both X Y)}

variable {B₀ C₀ : Matrix X Y ℂ} {r s : ℝ}


theorem sylvester_injective (ha : 0 < a) (hx : MinWeight g a) (hy : MinWeight f a) :
    Function.Injective (sylvester g f) := by
  refine (injective_iff_map_eq_zero _).mpr fun C hc => ?_
  have hz : restricted g f (0 : Matrix X Y ℂ) = 0 := by simp [restricted]
  obtain ⟨he,ht⟩ := sylvester_range (C:=0) (hc.trans hz.symm)
  have hw := transport_floor he hx hy
  have hn : hsPair (transport g f C) C = 0 := by
    calc
      _ = hsPair (transport g f C) (restricted g f C) := by rw [he]
      _ = _ := by rw [← restrict_pair,ht,hz]; simp [hsPair]
  rw [hn] at hw
  exact sizeSq_zero (nonpos_of_mul_nonpos_right hw ha)

theorem sylvester_exists (g : Net X E) (f : Net Y R) (C : Matrix X Y ℂ) :
    ∃ B : Matrix X Y ℂ, restricted g f B = B ∧
      restricted g f (transport g f B) = restricted g f C := by
  obtain ⟨a,ha,hx⟩ := minWeight_exists g
  obtain ⟨b,hb,hy⟩ := minWeight_exists f
  have hi : Function.Injective (sylvester g f) :=
    sylvester_injective (lt_min ha hb)
      (fun x => (hx x).imp_right ((min_le_left a b).trans ·))
      (fun y => (hy y).imp_right ((min_le_right a b).trans ·))
  obtain ⟨B,hB⟩ := LinearMap.injective_iff_surjective.mp hi (restricted g f C)
  exact ⟨B,sylvester_range hB⟩

theorem rate_bounds (ha : 0 < a) (hx : MinWeight g a) (hy : MinWeight f a)
    (hx' : ∀ x, weightAt g x ≤ b) (hy' : ∀ y, weightAt f y ≤ b)
    (hb : restricted g f B' = B') (he : restricted g f (transport g f B') = restricted g f C) :
    a * rate g f C B' ≤ sizeSq (restricted g f C) ∧
    sizeSq (restricted g f C) ≤ b * rate g f C B' := by
  have hn : rate g f C B' = hsPair (transport g f B') B' := by
    change hsPair (restricted g f C) B' = _
    rw [← he,restrict_pair,hb]
  constructor
  · have ht := sizeSq_nonneg (restricted g f C - a • B')
    rw [sizeSq_sub,show hsPair (restricted g f C) B' = rate g f C B' from rfl,hn] at ht
    rw [hn]
    nlinarith [mul_le_mul_of_nonneg_left (transport_floor hb hx hy) ha.le]
  rw [hn,← he]
  exact (restrict_size g f _).trans (transport_cap hb hx' hy')

end Fermi

end Exciton
