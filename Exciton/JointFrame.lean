module

public import Exciton.SpinShuffle
public import Exciton.SpinGreen

/-! The full two-component gap and the vanishing of the first-order compression. -/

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

def productFrame (h : Connected g U) (k : Connected f U) (L : Finset X) (O' : Finset Y) :=
  (frame h L ⊗ₖ frame k O').submatrix (shuffle X Y) (Equiv.refl (Magnet.Band L × Magnet.Band O'))

def productGap (h : Connected g U) (k : Connected f U) (L : Finset X) (O' : Finset Y) :=
  min (bandGap (atHalf_hermitian g U) (frame h L)) (bandGap (atHalf_hermitian f U) (frame k O'))

theorem product_gap (h : Connected g U) (hs : Alternating g L) (hx : Lᶜ.card ≤ L.card)
    (k : Connected f U) (ks : Alternating f O') (hy : O'ᶜ.card ≤ O'.card) :
    Gapped (unionH g f U) (productFrame h k L O') (productGap h k L O') := by
  rw [union_eq h.proper k.proper]
  exact ((single_gap (frame_floor h hs hx)).tensor
    (single_gap (frame_floor k ks hy))).rename (shuffle X Y)

omit [Fintype X] in
theorem dock_slot (m : ℕ) : channel (dock m) (dock m) = slot (X:=X) m := by
  ext ⟨i,j⟩ ⟨a,b⟩
  by_cases e : i = a.val <;> simp [channel,dock,slot,embed,kroneckerMap_apply,Matrix.map_apply,e]

theorem product_col (h : Connected g U) (k : Connected f U)
    (i : Magnet.Band L × Magnet.Band O') : (productFrame h k L O').col i =
    population (h.vec (band_size i.1)) (k.vec (band_size i.2)) := by
  rw [population_eq,plant,plant,dock_slot,dock_slot]
  rfl

theorem compress_product (h : Connected g U) (k : Connected f U)
    (A : Mat (Both X Y)) (i j : Magnet.Band L × Magnet.Band O') :
    ((productFrame h k L O')ᴴ * A * productFrame h k L O') i j =
      star (population (h.vec (band_size i.1)) (k.vec (band_size i.2))) ⬝ᵥ
        A *ᵥ population (h.vec (band_size j.1)) (k.vec (band_size j.2)) := by
  rw [← product_col h k i,← product_col h k j,Matrix.mul_assoc]
  rfl

theorem perturb_vanish (h : Connected g U) (k : Connected f U) (L : Finset X) (O' : Finset Y)
    (C : Matrix X Y ℂ) :
    (productFrame h k L O')ᴴ * perturb C * productFrame h k L O' = 0 := by
  ext i j; rw [compress_product,no_first]; rfl


end Virtual

end Exciton
