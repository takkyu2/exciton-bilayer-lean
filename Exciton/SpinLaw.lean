module

public import Exciton.JointFrame

/-! All matrix elements of the virtual spin operator in one isometric frame. -/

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

def law (h : Connected g U) (k : Connected f U) (L : Finset X) (O' : Finset Y)
    (C : Matrix X Y ℂ) (δ : ℝ) : Mat (Magnet.Band L × Magnet.Band O') :=
  if hx : Lᶜ.card < L.card ∧ O'ᶜ.card < O'.card then
    Matrix.of fun i j =>
      spinEntry L O' (offset h k hx.1 hx.2 C δ) (bond h k hx.1 hx.2 C) δ
        i.1.val i.2.val j.1.val j.2.val
  else closedShift h k L O' C • 1

set_option maxHeartbeats 800000 in
theorem virtual_compress (h : Connected g U) (hs : Alternating g L)
    (k : Connected f U) (ks : Alternating f O') {δ : ℝ} (hc : Aligned L O' C δ) :
    (productFrame h k L O')ᴴ * virtualH g f U C * productFrame h k L O' =
      law h k L O' C δ := by
  ext ⟨a,b⟩ ⟨m,n⟩
  rw [compress_product,law]
  split
  · next hy =>
      exact spin_entry h hs k ks hy.1 hy.2 (band_lo m) (band_hi m) (band_lo n)
        (band_hi n) (band_lo a) (band_hi a) (band_lo b) (band_hi b)
        (h.unit _) (k.unit _) (h.unit _) (k.unit _) hc
  next hy =>
    have he : Lᶜ.card = L.card ∨ O'ᶜ.card = O'.card := by
      have hm := (band_lo m).trans (band_hi m)
      have hn := (band_lo n).trans (band_hi n)
      omega
    have ht := closed_entry h hs k ks he (band_lo m) (band_hi m) (band_lo n)
      (band_hi n) (band_lo a) (band_hi a) (band_lo b) (band_hi b)
      (h.unit (band_size m)) (k.unit (band_size n)) (h.unit (band_size a)) (k.unit (band_size b)) hc
    simpa [Matrix.smul_apply,Matrix.one_apply,Prod.mk.injEq,Subtype.val_inj] using ht


end Virtual

end Exciton
