module

public import Exciton.FlintIsland

/-! Twice the directed contact phase is exactly canceled by the charged transition. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton.Flint
set_option backward.isDefEq.respectTransparency false

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion Layout Defect Desk
open scoped ComplexOrder ComplexConjugate Kronecker MatrixOrder
variable {X Y : Type}

theorem opposite (x : ℝ) : Virtual.phase (-x) = (Virtual.phase x)⁻¹ := by
  simp [Virtual.phase,Complex.exp_neg]

theorem zero_phase (x y : ℝ) (he : x+y=0) : Virtual.phase x * Virtual.phase y = 1 := by
  rw [compose,he,phase_zero]

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

theorem entry_step (L : Finset X) (O' : Finset Y) (s j : ℂ) (δ p q : ℝ) (a b m n : ℕ) :
    let z := Virtual.phase (p-q)
    let y := Virtual.phase (2*p*((m:ℝ)-a)+2*q*((n:ℝ)-b))
    let H := spinEntry L O' s j δ a b m n
    (H + (z^2-1)*outEntry L O' j a b m n +
      (z⁻¹^2-1)*conj (outEntry L O' j m n a b)) * y = H := by
  intro z y H
  have hd : mainEntry X Y s j δ a b m n * y = mainEntry X Y s j δ a b m n := by
    unfold mainEntry; split
    next he => obtain ⟨rfl,rfl⟩ := he; simp [y]
    simp
  have hf : z^2 * y * outEntry L O' j a b m n = outEntry L O' j a b m n := by
    unfold outEntry; split
    next he =>
      obtain ⟨rfl,rfl⟩ := he
      dsimp only [z,y]
      rw [sq,compose,zero_phase _ _ (by push_cast; ring),one_mul]
    simp
  have hr : z⁻¹^2 * y * conj (outEntry L O' j m n a b) = conj (outEntry L O' j m n a b) := by
    unfold outEntry; split
    next he =>
      obtain ⟨rfl,rfl⟩ := he
      dsimp only [z,y]
      rw [← opposite,sq,compose,zero_phase _ _ (by push_cast; ring),one_mul]
    simp
  unfold H spinEntry
  linear_combination hd + hf + hr

variable {E R : Type} [Fintype E] [Fintype R] {g : Net X E} {f : Net Y R} {U : ℝ}

theorem law_step (h : Connected g U) (k : Connected f U) (L : Finset X) (O' : Finset Y)
    (C : Matrix X Y ℂ) (δ p q : ℝ) (i j : Magnet.Band L × Magnet.Band O') :
    phasedLaw h k L O' C δ (Virtual.phase (p-q)) i j *
      Virtual.phase (2*p*((j.1.val:ℝ)-i.1.val)+2*q*((j.2.val:ℝ)-i.2.val)) =
    phasedLaw h k L O' C δ (Virtual.phase 0) i j := by
  by_cases ht : Lᶜ.card < L.card ∧ O'ᶜ.card < O'.card
  · simp only [phasedLaw,phase_zero,one_pow,inv_one,sub_self,zero_smul,add_zero,law,dite_eq_left ht,
      forwardLaw,Matrix.zero_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,of_apply,
      conjTranspose_apply,Complex.star_def]
    exact entry_step L O' _ _ δ p q i.1.val i.2.val j.1.val j.2.val
  by_cases he : i = j
  · subst j; simp [phasedLaw,forwardLaw,ht]
  simp [phasedLaw,law,forwardLaw,ht,he]

end Exciton.Flint
