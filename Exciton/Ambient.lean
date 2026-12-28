module

public import Exciton.Slot

/-! The minimum over all particle and hole numbers occurs precisely on the neutral spin ladder. -/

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

theorem supported_energy (hg : Proper g)
    (he : atHalf g U *ᵥ v' = bottom (atHalf_hermitian g U) • v')
    {i : Fock X} (hi : v' i ≠ 0) (hm : counts i = (m,m)) :
    groundEnergy g m U 0 0 = bottom (atHalf_hermitian g U) := by
  let a : Sector X m := (⟨i.1,congrArg Prod.fst hm⟩,⟨i.2,congrArg Prod.snd hm⟩)
  have hn : m ≤ Fintype.card X := a.1.property.ge.trans (card_le_univ _)
  let _ := fixed_nonempty hn
  have hw : (slot m)ᴴ *ᵥ v' ≠ 0 := by
    rw [read_slot]; exact fun h => hi (congrFun h a)
  exact le_antisymm (minimum_le (H_hermitian ..) hw (through_vec (slot_pull hg m U) he))
    (ambient_le hg hn U)

theorem global_bottom (h : Connected g U) (hs : Alternating g L) (hsz : Lᶜ.card ≤ L.card) :
    bottom (atHalf_hermitian g U) = groundEnergy g Lᶜ.card U 0 0 := by
  obtain ⟨w,hw,he⟩ := choose_ground (atHalf_hermitian g U)
  obtain ⟨⟨s,t⟩,hi⟩ := Function.ne_iff.mp hw
  have ht : s.card = t.card := by
    by_contra hn; exact hi (neutrality h.proper h.repels he hn)
  have hem := supported_energy (m := s.card) h.proper he hi (Prod.ext rfl ht.symm)
  exact le_antisymm (ambient_le h.proper (card_le_univ _) U)
    ((window h hs hsz (card_le_univ s)).1.trans hem.le)

theorem global_support (h : Connected g U) (hs : Alternating g L) (hsz : Lᶜ.card ≤ L.card)
    (he : atHalf g U *ᵥ v' = bottom (atHalf_hermitian g U) • v')
    (hi : v' (s,t) ≠ 0) : s.card = t.card ∧ Lᶜ.card ≤ s.card ∧ s.card ≤ L.card := by
  have ht : s.card = t.card := by
    by_contra hn; exact hi (neutrality h.proper h.repels he hn)
  have hem := supported_energy (m := s.card) h.proper he hi (Prod.ext rfl ht.symm)
  exact ⟨ht,(window h hs hsz (card_le_univ s)).2.mp (hem.trans (global_bottom h hs hsz))⟩

theorem global_level (h : Connected g U) (hs : Alternating g L) (hsz : Lᶜ.card ≤ L.card)
    (hl : Lᶜ.card ≤ m) (hr : m ≤ L.card) :
    groundEnergy g m U 0 0 = bottom (atHalf_hermitian g U) :=
  (constant_energy h hs hl hr).trans (global_bottom h hs hsz).symm

theorem global_lift (h : Connected g U) (hs : Alternating g L) (hsz : Lᶜ.card ≤ L.card)
    (hl : Lᶜ.card ≤ m) (hr : m ≤ L.card) {v : Sector X m → ℂ}
    (he : H g m U 0 0 *ᵥ v = groundEnergy g m U 0 0 • v) :
    atHalf g U *ᵥ (slot m *ᵥ v) = bottom (atHalf_hermitian g U) • (slot m *ᵥ v) := by
  rw [← global_level h hs hsz hl hr]
  exact through_vec (slot_push h.proper m U) he

theorem global_read (h : Connected g U) (hs : Alternating g L) (hsz : Lᶜ.card ≤ L.card)
    (hl : Lᶜ.card ≤ m) (hr : m ≤ L.card)
    (he : atHalf g U *ᵥ v' = bottom (atHalf_hermitian g U) • v') :
    H g m U 0 0 *ᵥ ((slot m)ᴴ *ᵥ v') = groundEnergy g m U 0 0 • ((slot m)ᴴ *ᵥ v') := by
  rw [global_level h hs hsz hl hr]
  exact through_vec (slot_pull h.proper m U) he

end Magnet

end Exciton
