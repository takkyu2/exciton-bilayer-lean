module

public import Exciton.Dock

/-! Embedding the adjacent component sectors into the uncompressed two-component generator. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y E R : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype E] [Fintype R] {g : Net X E} {f : Net Y R}
    {m n : ℕ} {U : ℝ} {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}

def largePart (g : Net X E) (U : ℝ) :=
  -Magnet.drive g U - (bottom (atHalf_hermitian g U) / 2) • (1 : Mat (Finset X))

def supportProbe (X : Type) [Fintype X] [DecidableEq X] (x : X) := singleHop x x

def combined (g : Net X E) (f : Net Y R) (U : ℝ) :=
  tandem (largePart g U) (largePart f U)

def allProbes (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] :=
  together (supportProbe X) (supportProbe Y)

theorem dock_motion (g : Net X E) (U : ℝ) (m : ℕ) :
    Through (dock m) (Magnet.drive g U) (drift g m U 0) := by
  have h₁ : Through (dock m) (oneWay g) (walk g m 0) := by
    unfold oneWay walk
    simp only [Pi.zero_apply,weight,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,
      Complex.coe_smul]
    exact Through.sum univ fun i _ => (dock_number ..).real _
  have h₂ : Through (dock m) (oneWay g)ᴴ (walk g m 0)ᴴ := by
    simp only [oneWay,walk,conjTranspose_sum,conjTranspose_smul,singleHop_adj,O_adj,
      Pi.zero_apply,weight,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,
      Complex.coe_smul,star_trivial]
    exact Through.sum univ fun i _ => (dock_number ..).real _
  have h₃ : Through (dock (X:=X) m) (Magnet.mass X)
      ((m:ℝ) • (1:Mat (Fixed X m))) := by
    rw [← Complex.coe_smul,Complex.ofReal_natCast,← number_sum]
    exact Through.sum univ fun i _ => dock_number ..
  have h := (h₁.add h₂).sub (h₃.real (U/2))
  rw [smul_smul,div_mul_eq_mul_div] at h
  exact h

theorem dock_part (h : Connected g U) (hs : Alternating g L)
    (hl : Lᶜ.card ≤ m) (hr : m ≤ L.card) :
    Through (dock m) (largePart g U) (part g m U) := by
  rw [part,global_level h hs (hl.trans hr) hl hr]
  exact (dock_motion g U m).neg.sub (Through.one.real _)

theorem through_tensor {I J A B : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype B]
    {V : Matrix I J ℂ} {W : Matrix A B ℂ} {H : Mat I} {H' : Mat J}
    {K : Mat A} {K' : Mat B} (h : Through V H H') (k : Through W K K') :
    Through (V ⊗ₖ W) (H ⊗ₖ K) (H' ⊗ₖ K') := by
  rw [Through,← mul_kronecker_mul,← mul_kronecker_mul,h,k]

theorem dock_combined (h : Connected g U) (hs : Alternating g L)
    (hl : Lᶜ.card ≤ m) (hr : m ≤ L.card) (k : Connected f U) (ks : Alternating f O')
    (kl : O'ᶜ.card ≤ n) (kr : n ≤ O'.card) :
    Through (dockPair m n) (combined g f U) (pairPart g f m n U) :=
  (through_tensor (dock_part h hs hl hr) .one).add (through_tensor .one (dock_part k ks kl kr))

theorem dock_probe (m n : ℕ) (i : X ⊕ Y) :
    Through (dockPair m n) (allProbes X Y i) (pairProbe X Y m n i) := by
  cases i with
  | inl x => exact through_tensor (dock_number x x m) .one
  | inr y => exact through_tensor .one (dock_number y y n)


end Virtual

end Exciton
