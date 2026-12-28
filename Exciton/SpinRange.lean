module

public import Exciton.Witness

/-! The set of canonical sectors of lowest energy is the exact closed interval of sublattice sizes. -/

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

omit [DecidableEq I] in
theorem strict_step [Nonempty J] {W : Matrix J I ℂ} {w : I → ℂ}
    (hv : V.IsHermitian) (h : Through W V A) (he : A *ᵥ w = e • w) (hw : W *ᵥ w ≠ 0)
    (hz : ∀ v : J → ℂ, V *ᵥ v = bottom hv • v → Wᴴ *ᵥ v = 0) :
    bottom hv < e := by
  have ht := through_vec h he
  apply lt_of_le_of_ne (minimum_le hv hw ht)
  intro ht'
  rw [← ht'] at ht
  exact hw (dotProduct_star_self_eq_zero.mp (by rw [inner_swap,hz _ ht,dotProduct_zero]))

theorem falling (h : Connected g U) (hs : Alternating g L)
    (hl : m < Lᶜ.card) (hr : m < L.card) :
    groundEnergy g (m+1) U 0 0 < groundEnergy g m U 0 0 := by
  have hn : m+1 ≤ Fintype.card X := hr.trans_le (card_le_univ _)
  let _ := fixed_nonempty hn
  obtain ⟨A,ha,_,he,_⟩ := h.ground ((Nat.le_succ _).trans hn)
  exact strict_step (H_hermitian ..) (raise_intertwines h.proper hs m U) he
    (below_live hr ha) fun _ => bottom_weight h hs hl hr

theorem rising (h : Connected g U) (hs : Alternating g L)
    (hl : Lᶜ.card ≤ m) (hr : L.card ≤ m) (hm : m < Fintype.card X) :
    groundEnergy g m U 0 0 < groundEnergy g (m+1) U 0 0 := by
  let _ := fixed_nonempty hm.le
  obtain ⟨A,ha,_,he,_⟩ := h.ground (Nat.succ_le_of_lt hm)
  have ht := through_adjoint (raise_intertwines h.proper hs m U) (H_hermitian ..) (H_hermitian ..)
  apply strict_step (H_hermitian ..) ht he (above_live hl hm ha)
  rw [conjTranspose_conjTranspose]
  exact fun _ => top_weight h hs hl hr hm.le

theorem left_gap (h : Connected g U) (hs : Alternating g L) (hsz : Lᶜ.card ≤ L.card)
    (hm : m < Lᶜ.card) :
    groundEnergy g Lᶜ.card U 0 0 < groundEnergy g m U 0 0 := by
  have ht (n : ℕ) (hn : n < Lᶜ.card) := falling h hs hn (hn.trans_le hsz)
  have aux (n : ℕ) (hlo : m < n) (hhi : n ≤ Lᶜ.card) :
      groundEnergy g n U 0 0 < groundEnergy g m U 0 0 := by
    induction n,hlo using Nat.le_induction with
    | base => exact ht _ hm
    | succ k hk ih => exact (ht k hhi).trans (ih (by omega))
  exact aux _ hm le_rfl

theorem right_gap (h : Connected g U) (hs : Alternating g L) (hsz : Lᶜ.card ≤ L.card)
    (hl : L.card < m) (hm : m ≤ Fintype.card X) :
    groundEnergy g Lᶜ.card U 0 0 < groundEnergy g m U 0 0 := by
  rw [← constant_energy h hs hsz le_rfl]
  induction m,hl using Nat.le_induction with
  | base => exact rising h hs hsz le_rfl hm
  | succ k hk ih => exact (ih (by omega)).trans (rising h hs (by omega) (by omega) hm)

theorem window (h : Connected g U) (hs : Alternating g L) (hsz : Lᶜ.card ≤ L.card)
    (hm : m ≤ Fintype.card X) :
    groundEnergy g Lᶜ.card U 0 0 ≤ groundEnergy g m U 0 0 ∧
    (groundEnergy g m U 0 0 = groundEnergy g Lᶜ.card U 0 0 ↔
      Lᶜ.card ≤ m ∧ m ≤ L.card) := by
  rcases lt_or_ge m Lᶜ.card with hl|hl
  · have ht := left_gap h hs hsz hl
    exact ⟨ht.le,iff_of_false ht.ne' (fun e => hl.not_ge e.1)⟩
  rcases lt_or_ge L.card m with hr|hr
  · have ht := right_gap h hs hsz hr hm
    exact ⟨ht.le,iff_of_false ht.ne' (fun e => hr.not_ge e.2)⟩
  have ht := constant_energy h hs hl hr
  exact ⟨ht.ge,iff_of_true ht ⟨hl,hr⟩⟩

end Magnet

end Exciton
