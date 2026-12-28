module

public import Exciton.Entropy

/-! Explicit orthogonal projections onto all two-charge sectors. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Thermal

open Embed Weak Virtual Circuit
open scoped ComplexOrder ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A B C D P Q S : Mat I} {W : Matrix I J ℂ} {a b c d t : ℝ}

variable {P' B' D' : Mat J} {γ δ : ℝ}
open scoped MatrixOrder
variable {G F H R : Mat I} {x y z : ℝ}
open Cold Defect
variable {M N : Mat I} {c u v : ℝ}
open Magnet
variable {Z : Type} [Fintype Z] [DecidableEq Z] {m k n : ℕ}

def sectionAt (Z : Type) [DecidableEq Z] (m k : ℕ) : Mat (Fock Z) :=
  diagonal fun i => if counts i = (m,k) then 1 else 0

theorem section_cut (Z : Type) [Fintype Z] [DecidableEq Z] (m k : ℕ) :
    Cut (sectionAt Z m k) := by
  constructor
  · rw [IsHermitian,sectionAt,diagonal_conjTranspose]
    congr 1
    funext i
    simp
  rw [sectionAt,diagonal_mul_diagonal]
  congr 1
  funext i
  simp

theorem section_equal (Z : Type) [Fintype Z] [DecidableEq Z] (m : ℕ) :
    sectionAt Z m m = (slot m * (slot m)ᴴ : Mat (Fock Z)) := by
  ext i j
  by_cases he : counts i = (m,m)
  · let a : Sector Z m := (⟨i.1,congrArg Prod.fst he⟩,⟨i.2,congrArg Prod.snd he⟩)
    change sectionAt Z m m (embed m a) j = _
    change _ = (slot m * (slot m)ᴴ : Mat (Fock Z)) (embed m a) j
    have hh : counts (embed m a) = (m,m) := he
    rw [Matrix.mul_apply,sum_eq_single a]
    · by_cases ht : embed m a = j
      · subst j; simp [sectionAt,hh,slot]
      simp [sectionAt,ht,Ne.symm ht,slot]
    · intro r _ hr
      simp [slot,(Orbital.embed_inj m).eq_iff,Ne.symm hr]
    simp
  have ht : ∀ a : Sector Z m, i ≠ embed m a := by
    rintro a rfl
    exact he (Prod.ext a.1.property a.2.property)
  simp [sectionAt,Matrix.mul_apply,he,ht,slot,diagonal_apply]

theorem electron_total (Z : Type) [Fintype Z] [DecidableEq Z] (m k : ℕ) :
    species (Magnet.mass Z) false * sectionAt Z m k = (m:ℝ) • sectionAt Z m k := by
  rw [species_diag]
  ext i j
  rw [diagonal_mul,Matrix.smul_apply,Complex.real_smul]
  by_cases h : counts i = (m,k)
  · have he : i.1.card = m := congrArg Prod.fst h
    simp [kind,he]
  simp [sectionAt,diagonal_apply,h]

end Thermal

end Exciton
