module

public import Exciton.FanRate
public import Exciton.CoupledScalar

/-! The centered heat on the two trees follows exactly from their internal second-order bond. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Grove

open Fermi Cold Weak Magnet Virtual
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {A : Type} [Fintype A] [DecidableEq A]
    {t U a b : ℝ} {s r : ℕ} [NeZero s] [NeZero r]

namespace Fan
variable (D : Fan A) {i j : A} {k : Fin (len s r)} {l : Fin (2*r)}

open Coupled Filter Topology
variable {b₀ b₁ H₀ H₁ F ε : ℝ} {ht : 0 < t} {hu : 0 < U}

def program (s r : ℕ) [NeZero s] [NeZero r] (ht : 0 < t) (hu : 0 < U) (b F : ℝ) :=
  let k := (D.tree s r).connected ht hu
  let L := majority (Shaft A s r) (Bud A r)
  let C := parallel (D.core s r)
  let e := labels (count_width A s r)
  driven (count A r) ((law k k L L C 1).submatrix e e) b U F

def Field (s r : ℕ) [NeZero s] [NeZero r] (ht : 0 < t) (hu : 0 < U) (b F ε : ℝ) :=
  let n := count A r
  let J := D.coreRate s r ht hu
  let v := Coupled.center b U J F
  let κ := Coupled.factor n v
  Zone n v (strength b U J) κ ∧ AccurateAt (D.program s r ht hu b F) v κ ε

theorem field (he : D.Exchange s r ht hu)
    (hk : Coupled.Range s b₀ b₁ H₀ H₁ b F) (hp : 0 < ε)
    (ha : ∀ v g, Window (count A r) v g (b₀*s/1352) (32*b₁*s) (H₀/(64*s)) →
      Accurate (count A r) v g ε) : D.Field s r ht hu b F ε := by
  have hw := (D.core_bounds he).window hk
  refine ⟨hw.zone,?_⟩
  obtain ⟨d,hd⟩ := heat_law ((D.tree s r).connected ht hu) (majority_wins _ _)
    (count_width A s r) (D.mirror_ne s r) (hk.cold.trans_le hk.low) hu F
  unfold program
  dsimp only
  rw [hd]
  exact (ha _ _ hw).shift hp.le d

omit [DecidableEq A] in
theorem count_increases [Nonempty A] : Tendsto (fun r => count A r) atTop atTop := by
  apply tendsto_atTop_mono (f:=id) _ tendsto_id
  intro r
  have hp := Fintype.card_pos (α:=A)
  have he := Nat.mul_le_mul_right (2*r) hp
  unfold count
  change r ≤ _
  omega

end Fan

end Grove

end Exciton
