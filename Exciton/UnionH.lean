module

public import Exciton.DockBridge

/-! One single operator for all neighboring weights of the two component multiplets. -/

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
    {M : Mat (Fixed X m)} {P : Mat (Fixed Y n)}
    {N : Mat (Fixed X (m+1))} {Q : Mat (Fixed Y (n+1))}

abbrev Both (X Y : Type) := (Finset X × Finset Y) × (Finset X × Finset Y)

def unionH (g : Net X E) (f : Net Y R) (U : ℝ) :=
  intermediate (combined g f U) (combined g f U) (allProbes X Y) (allProbes X Y) U

theorem combined_hermitian (g : Net X E) (f : Net Y R) (U : ℝ) :
    (combined g f U).IsHermitian := by
  simp [combined,tandem,largePart,IsHermitian,Magnet.drive,Magnet.mass,conjTranspose_kronecker,
    conjTranspose_sum,add_comm]

theorem allProbes_hermitian (i : X ⊕ Y) : (allProbes X Y i).IsHermitian := by
  cases i <;> simp [allProbes,together,supportProbe,IsHermitian,conjTranspose_kronecker]

theorem unionH_hermitian (g : Net X E) (f : Net Y R) (U : ℝ) : (unionH g f U).IsHermitian :=
  intermediate_hermitian (combined_hermitian ..) (combined_hermitian ..) allProbes_hermitian
    allProbes_hermitian U

def orientation (g : Net X E) (f : Net Y R) (U : ℝ) (C : Matrix X Y ℂ) :=
  advance (green (unionH_hermitian g f U)) (bridge C)

def population (M : Mat (Fixed X m)) (P : Mat (Fixed Y n)) :=
  channel (dockPair m n) (dockPair m n) *ᵥ flat (M ⊗ₖ P)

def event (g : Net X E) (f : Net Y R) (U : ℝ) (C : Matrix X Y ℂ)
    (M : Mat (Fixed X m)) (Q : Mat (Fixed Y (n+1)))
    (N : Mat (Fixed X (m+1))) (P : Mat (Fixed Y n)) :=
  star (population N P) ⬝ᵥ orientation g f U C *ᵥ population M Q

theorem event_value (h : Connected g U) (hs : Alternating g L)
    (k : Connected f U) (ks : Alternating f O')
    (hl : Lᶜ.card ≤ m) (hr : m < L.card) (kl : O'ᶜ.card ≤ n) (kr : n < O'.card)
    (hm : UnitState g U M) (hq : UnitState f U Q)
    (hn : UnitState g U N) (hp : UnitState f U P) (C : Matrix X Y ℂ) :
    event g f U C M Q N P = -exchange g f U M Q N P C := by
  have ht := (cross_pass C m n).project (unionH_hermitian g f U)
    (dock_combined h hs (hl.trans (Nat.le_succ _)) hr k ks kl kr.le)
    (dock_combined h hs hl hr.le k ks (kl.trans (Nat.le_succ _)) kr)
    (dock_probe _ _) (dock_probe _ _) (pair_recognizes X Y m n) (pair_rest h.proper k.proper hn hp)
    (pair_rest h.proper k.proper hm hq) h.repels
  rw [event,population,population,inner_swap,mulVec_mulVec,mulVec_mulVec,
    orientation,ht]
  have ha := amplitude h.proper k.proper h.repels hm hq hn hp C 0 0
  rw [passage,crossing,sub_self,show weight 1 0 = 1 by simp [weight],one_smul,one_mul] at ha
  exact ha


end Virtual

end Exciton
