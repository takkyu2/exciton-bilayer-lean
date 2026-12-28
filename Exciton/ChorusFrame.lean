module

public import Exciton.Chorus

/-! Intertwine the full Fock pair sum with the finite ladder, including both terminal weights. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder

variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {m n : ℕ}
    {g : Net X E} {U : ℝ} {L : Finset X} {i j : Magnet.Band L}

def vocal (L : Finset X) (b : Bool) : Mat (Magnet.Band L) :=
  Matrix.of fun i j =>
    if b then (if i.val = j.val+1 then (rung L j.val:ℂ) else 0)
    else (if j.val = i.val+1 then (rung L i.val:ℂ) else 0)

theorem chorus_frame (h : Connected g U) (hs : Alternating g L) (b : Bool) :
    chorus L b * frame h L = frame h L * vocal L b := by
  ext x j
  change (chorus L b *ᵥ Magnet.wave h j) x = _
  have h₁ := band_lo j
  have h₂ := band_hi j
  rw [Matrix.mul_apply]
  cases b
  · by_cases he : j.val = Lᶜ.card
    · rw [chorus_low h hs he,Pi.zero_apply]
      exact (sum_eq_zero fun i _ => by
        have hh : j.val ≠ i.val+1 := by have := band_lo i; omega
        simp [vocal,hh]).symm
    let i : Magnet.Band L := ⟨j.val-1,mem_Icc.mpr ⟨by omega,by omega⟩⟩
    have hi : j.val = i.val+1 := by dsimp [i]; omega
    rw [(chorus_step h hs hi).2,sum_eq_single i]
    · simp [vocal,hi,frame,mul_comm]
    · intro k _ hk
      have hh : j.val ≠ k.val+1 := fun h => hk (Subtype.ext (Nat.succ.inj (h.symm.trans hi)))
      simp [vocal,hh]
    simp
  by_cases he : j.val = L.card
  · rw [chorus_high h hs he,Pi.zero_apply]
    exact (sum_eq_zero fun i _ => by
      have hh : i.val ≠ j.val+1 := by have := band_hi i; omega
      simp [vocal,hh]).symm
  let i : Magnet.Band L := ⟨j.val+1,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  have hi : i.val = j.val+1 := rfl
  rw [(chorus_step h hs hi).1,sum_eq_single i]
  · simp [vocal,hi,frame,mul_comm]
  · intro k _ hk
    have hh : k.val ≠ j.val+1 := fun h => hk (Subtype.ext h)
    simp [vocal,hh]
  simp

theorem chorus_on_proj (h : Connected g U) (hs : Alternating g L) (b : Bool) :
    chorus L b * (∑ i : Magnet.Band L, atom h i i) =
    ∑ i, ∑ j, vocal L b i j • atom h i j := by
  unfold atom
  rw [unit_sum,← Matrix.mul_assoc,chorus_frame h hs,unit_expansion]

end Embed

end Exciton
