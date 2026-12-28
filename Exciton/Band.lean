module

public import Exciton.UnitState

/-! An exact isometric realization of the full lowest subspace, one column for each weight. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Magnet

open Cold
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B C D K : Mat I} {V : Mat J} {v : J → ℂ} {r : ℝ}
open Spread Weak
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {m : ℕ}
    {g : Net X E} {U e : ℝ} {M : Mat (Fixed X m)} {x y z : X} {a b : Fixed X m}
variable {s t : Finset X} {c : Fixed X (m+1)} {σ : X → ℂ}

variable {L : Finset X}
variable {F T : Mat (Finset X)} {v' : Fock X → ℂ}

abbrev Band (L : Finset X) := ↥(Finset.Icc Lᶜ.card L.card)

theorem band_card (L : Finset X) :
    Fintype.card (Band L) = L.card + 1 - Lᶜ.card := by
  simp [Band,Nat.card_Icc]

variable {k l : Band L}

theorem band_lo (k : Band L) : Lᶜ.card ≤ k.val := (mem_Icc.mp k.property).1

theorem band_hi (k : Band L) : k.val ≤ L.card := (mem_Icc.mp k.property).2

theorem band_size (k : Band L) : k.val ≤ Fintype.card X := (band_hi k).trans (card_le_univ _)

def wave (h : Connected g U) (k : Band L) : Fock X → ℂ :=
  slot k.val *ᵥ flat (h.vec (band_size k))

def frame (h : Connected g U) (L : Finset X) : Matrix (Fock X) (Band L) ℂ :=
  Matrix.of fun i k => wave h k i

theorem wave_first (h : Connected g U) (hs : Alternating g L) (k : Band L) :
    atHalf g U *ᵥ wave h k = bottom (atHalf_hermitian g U) • wave h k :=
  global_lift h hs ((band_lo k).trans (band_hi k)) (band_lo k) (band_hi k)
    (h.unit (band_size k)).first

theorem wave_unit (h : Connected g U) (k : Band L) :
    star (wave h k) ⬝ᵥ wave h k = 1 := by
  unfold wave
  rw [inner_swap,read_slot]
  simp only [write_slot]
  exact (h.unit (band_size k)).unit

theorem wave_orthogonal (h : Connected g U) (hkl : k ≠ l) :
    star (wave h k) ⬝ᵥ wave h l = 0 := by
  unfold wave
  rw [inner_swap,read_slot]
  have hn (i : Sector X k.val) : counts (embed k.val i) ≠ (l.val,l.val) := by
    intro he; exact hkl (Subtype.ext (i.1.property.symm.trans (congrArg Prod.fst he)))
  simp only [slot_orthogonal _ _ (hn _)]
  exact dotProduct_zero _

theorem frame_unit (h : Connected g U) (L : Finset X) : (frame h L)ᴴ * frame h L = 1 := by
  ext k l
  rw [Matrix.mul_apply,Matrix.one_apply]
  change star (wave h k) ⬝ᵥ wave h l = _
  by_cases he : k = l
  · subst l; exact (wave_unit h k).trans (ite_eq_left rfl).symm
  exact (wave_orthogonal h he).trans (ite_eq_right he).symm

theorem frame_first (h : Connected g U) (hs : Alternating g L) :
    atHalf g U * frame h L = bottom (atHalf_hermitian g U) • frame h L := by
  ext i k
  exact congrFun (wave_first h hs k) i

theorem frame_coefficient (h : Connected g U) (k : Band L) (w : Fock X → ℂ) :
    ((frame h L)ᴴ *ᵥ w) k =
      star (flat (h.vec (band_size k))) ⬝ᵥ ((slot k.val)ᴴ *ᵥ w) := by
  change star (wave h k) ⬝ᵥ w = _
  rw [wave,inner_swap]

theorem frame_at (h : Connected g U) (c : Band L → ℂ) (k : Band L) (i : Sector X k.val) :
    (frame h L *ᵥ c) (embed k.val i) = c k * flat (h.vec (band_size k)) i := by
  rw [mulVec,dotProduct,sum_eq_single k]
  · simp [frame,wave,write_slot,mul_comm]
  · intro l _ he
    have hn : counts (embed k.val i) ≠ (l.val,l.val) := by
      intro hh; exact he (Subtype.ext (i.1.property.symm.trans (congrArg Prod.fst hh)).symm)
    simp [frame,wave,slot_orthogonal _ _ hn]
  simp

theorem frame_complete (h : Connected g U) (hs : Alternating g L) (hsz : Lᶜ.card ≤ L.card)
    (he : atHalf g U *ᵥ v' = bottom (atHalf_hermitian g U) • v') :
    frame h L *ᵥ ((frame h L)ᴴ *ᵥ v') = v' := by
  funext ⟨s,t⟩
  by_cases hb : s.card = t.card ∧ Lᶜ.card ≤ s.card ∧ s.card ≤ L.card
  · let k : Band L := ⟨s.card,mem_Icc.mpr hb.2⟩
    let i : Sector X k.val := (⟨s,rfl⟩,⟨t,hb.1.symm⟩)
    have ht := (h.unit (band_size k)).component h (band_size k)
      (global_read h hs hsz (band_lo k) (band_hi k) he)
    change (frame h L *ᵥ _) (embed k.val i) = v' (embed k.val i)
    rw [frame_at,frame_coefficient,← smul_eq_mul,← Pi.smul_apply,ht,read_slot]
  have hz : v' (s,t) = 0 := by
    by_contra hn; exact hb (global_support h hs hsz he hn)
  rw [hz,mulVec,dotProduct]
  refine sum_eq_zero fun k _ => ?_
  have hn : counts (s,t) ≠ (k.val,k.val) := by
    intro hh
    have h₁ : s.card = k.val := congrArg Prod.fst hh
    have h₂ : t.card = k.val := congrArg Prod.snd hh
    exact hb ⟨h₁.trans h₂.symm,h₁.symm ▸ band_lo k,h₁.symm ▸ band_hi k⟩
  simp [frame,wave,slot_orthogonal _ _ hn]

end Magnet

end Exciton
