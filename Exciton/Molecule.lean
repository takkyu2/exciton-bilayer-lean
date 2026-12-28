module

public import Exciton.Orbitals

/-! One-body diagonalization. The strong hopping is 2 and the chemical potential for both strings has magnitude 1. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Orbital

variable {X : Type} [Fintype X] [DecidableEq X]

variable {d : Pairing X} {x : X}

def step (d : Pairing X) (x y : X) (b : Bool) := field d x b true * field d y b false
def occup (d : Pairing X) (x : X) (b : Bool) := raw d x b true * raw d x b false

theorem step_adj (d : Pairing X) (x y : X) (b : Bool) : (step d x y b)ᴴ = step d y x b := by
  simp [step]

theorem pair_rotate (hx : d.mate x ≠ x) (hl : d.high x = false) (b : Bool) :
    step d x x b + step d (d.mate x) (d.mate x) b =
      occup d x b + occup d (d.mate x) b ∧
    step d x (d.mate x) b + step d (d.mate x) x b =
      occup d x b - occup d (d.mate x) b := by
  have hr (A : Mat (Space X)) : (invRoot * invRoot) • (A + A) = A := by
    rw [← two_smul ℂ,smul_smul,invRoot_two,one_smul]
  simp only [step,field,ite_eq_right hx,d.inv x,d.other x hx,hl,ite_eq_right (Ne.symm hx),
    Bool.false_eq_true,ite_false,Bool.not_false,ite_true,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,← smul_add]
  constructor
  · rw [← hr (occup d x b + occup d (d.mate x) b)]
    congr 1
    unfold occup
    noncomm_ring
  · rw [← hr (occup d x b - occup d (d.mate x) b)]
    congr 1
    unfold occup
    noncomm_ring

def hopping (d : Pairing X) (x : X) (b : Bool) :=
  if d.mate x = x then 0 else step d x (d.mate x) b + step d (d.mate x) x b
def signWeight (d : Pairing X) (x : X) : ℂ :=
  if d.mate x = x then 0 else if d.high x then -2 else 2

omit [Fintype X] [DecidableEq X] in
theorem other_neq (hx : d.mate x ≠ x) : d.mate (d.mate x) ≠ d.mate x :=
  fun he => hx (d.inv.injective he)

theorem pair_sums (d : Pairing X) (x : X) (b : Bool) :
    step d x x b + step d (d.mate x) (d.mate x) b =
      occup d x b + occup d (d.mate x) b ∧
    hopping d x b + hopping d (d.mate x) b =
      signWeight d x • occup d x b + signWeight d (d.mate x) • occup d (d.mate x) b := by
  by_cases hx : d.mate x = x
  · simp [hx,step,field,occup,hopping,signWeight]
  rw [hopping,hopping,signWeight,signWeight,ite_eq_right hx,ite_eq_right hx,
    ite_eq_right (other_neq hx),ite_eq_right (other_neq hx),d.inv,d.other x hx]
  cases hl : d.high x
  · obtain ⟨he,ht⟩ := pair_rotate hx hl b
    exact ⟨he,by rw [add_comm (step d (d.mate x) x b),ht]; simp; module⟩
  · have hl' : d.high (d.mate x) = false := by simp [d.other x hx,hl]
    obtain ⟨he,ht⟩ := pair_rotate (other_neq hx) hl' b
    rw [d.inv] at he ht
    exact ⟨by rw [add_comm,he,add_comm],by rw [add_comm (step d x (d.mate x) b),ht]; simp; module⟩

omit [DecidableEq X] in
theorem sum_pairs (d : Pairing X) {f g : X → Mat (Space X)}
    (h : ∀ x, f x + f (d.mate x) = g x + g (d.mate x)) :
    ∑ x, f x = ∑ x, g x := by
  have he := sum_congr (s₁ := univ) rfl fun x _ => h x
  let e : X ≃ X := d.inv.toPerm
  rw [sum_add_distrib,sum_add_distrib] at he
  change ∑ x, f x + ∑ x, f (e x) = ∑ x, g x + ∑ x, g (e x) at he
  rw [e.sum_comp f,e.sum_comp g] at he
  have hh (B : Mat (Space X)) : (1/2:ℂ) • (B+B) = B := by
    rw [← two_smul ℂ,smul_smul,one_div_mul_cancel (by norm_num),one_smul]
  simpa only [hh] using congrArg ((1/2:ℂ) • ·) he

theorem sum_occ (d : Pairing X) (b : Bool) :
    ∑ x, step d x x b = ∑ x, occup d x b := sum_pairs d (fun x => (pair_sums d x b).1)

theorem sum_hop (d : Pairing X) (b : Bool) :
    ∑ x, hopping d x b = ∑ x, signWeight d x • occup d x b :=
  sum_pairs d (fun x => (pair_sums d x b).2)

end Orbital
end Exciton
