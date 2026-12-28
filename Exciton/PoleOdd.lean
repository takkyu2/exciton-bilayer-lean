module

public import Exciton.PoleSplit
public import Exciton.GroundSign

/-! A single transfer is odd on the source island, a subspace protected at the charge scale. -/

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

variable {A₁ A₂ P₁ : Mat (Fock X)} {B₁ B₂ P₂ : Mat (Fock Y)}
    {δ ρ : ℝ}


def oddPart (X : Type) [Fintype X] [DecidableEq X] :=
  (1/2:ℝ) • ((1:Mat (Fock X))-Embed.mark X)

theorem odd_cut (X : Type) [Fintype X] [DecidableEq X] : Cut (oddPart X) := by
  have he : Embed.mark X * Embed.mark X = 1 := by
    rw [Embed.mark,channel_mul,parity_sq,channel_one]
  constructor
  · rw [IsHermitian,oddPart,conjTranspose_smul,conjTranspose_sub,conjTranspose_one,
      star_trivial,Embed.mark_adj.eq]
  rw [oddPart,Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_mul,Matrix.mul_sub (Embed.mark X),
    Matrix.one_mul,Matrix.mul_one,he]
  module

theorem odd_counts (X : Type) [Fintype X] [DecidableEq X] : Conserves counts (oddPart X) := by
  have hh : Conserves Finset.card (parity X) := by
    intro i j h
    by_cases hh : i = j
    · rw [hh]
    exact (h (by simp [parity,hh])).elim
  exact ((Conserves.one counts).sub (hh.cross hh)).smul _

theorem odd_cost (X : Type) [Fintype X] [DecidableEq X] : oddPart X ≤ imbalance X := by
  conv_lhs => rw [← sum_compress (odd_counts X)]
  refine sum_le_sum fun m _ => sum_le_sum fun k _ => ?_
  by_cases h : m = k
  · subst k
    have he : oddPart X * sectionAt X m m = 0 := by
      rw [oddPart,Matrix.smul_mul,Matrix.sub_mul,Matrix.one_mul,section_equal,
        ← Matrix.mul_assoc (Embed.mark X),Embed.mark_slot,sub_self,smul_zero]
    rw [sub_self,abs_zero,zero_smul,Matrix.mul_assoc,he,Matrix.mul_zero]
  have ht := cut_mono (section_cut X m k) (odd_cut X).le
  rw [Matrix.mul_one,(section_cut _ _ _).square] at ht
  exact ht.trans (le_smul_of_one_le_left (section_cut X m k).ge (sector_gap h))

theorem odd_compatible (hc : Conserves counts H) : Commute H (oddPart X) := by
  have ht : Commute H (Embed.mark X) := by
    show _ * _ = _ * _
    have he : Embed.mark X = diagonal (fun i : Fock X => (-1:ℂ)^i.1.card * (-1:ℂ)^i.2.card) := by
      ext ⟨x,y⟩ ⟨u,v⟩
      by_cases hx : x = u <;> by_cases hy : y = v <;>
        simp [Embed.mark,parity,channel,kroneckerMap_apply,hx,hy]
    rw [he]
    ext i j
    rw [mul_diagonal,diagonal_mul,mul_comm]
    by_cases hh : H i j = 0
    · simp [hh]
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (hc i j hh)
    rw [h₁,h₂]
  exact ((Commute.one_right _).sub_right ht).smul_right _

end Fermi

end Exciton
