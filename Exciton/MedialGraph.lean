module

public import Exciton.OrbitOrder
public import Exciton.Metric

/-! Spinless bilayers on a square or cubic lattice with p parallel intermediate sites per bond. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Medial

open Magnet Spread Cold Weak Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {S : ι → ℕ} [∀ i, NeZero (S i)]
    {p m k : ℕ} {t U ρ ω : ℝ}

abbrev Knot (S : ι → ℕ) (p : ℕ) := Point S × Option (ι × Fin p)
abbrev Wire (S : ι → ℕ) (p : ℕ) := Point S × (ι × Fin p) × Bool

def network (S : ι → ℕ) (p : ℕ) (t : ℝ) : Net (Knot S p) (Wire S p) where
  dst e := (e.1,some e.2.1)
  src e := (if e.2.2 then tip (e.1,e.2.1.1) else e.1,none)
  amp _ := t

def middle (S : ι → ℕ) [∀ i, NeZero (S i)] (p : ℕ) : Finset (Knot S p) :=
  univ.filter fun z => z.2 ≠ none

@[simp] theorem middle_iff (z : Knot S p) : z ∈ middle S p ↔ z.2 ≠ none := by
  simp [middle]

omit [Fintype ι] [∀ i, NeZero (S i)] in
theorem proper_net (t : ℝ) : Proper (network S p t) := by
  intro e h
  have hh := congrArg Prod.snd h
  simp [network] at hh

theorem alternating_net (t : ℝ) : Alternating (network S p t) (middle S p) := by
  intro e
  simp [color,network]

theorem lower_size (S : ι → ℕ) [∀ i, NeZero (S i)] (p : ℕ) :
    (middle S p)ᶜ.card = Fintype.card (Point S) := by
  have he : (middle S p)ᶜ = univ ×ˢ ({none} : Finset (Option (ι × Fin p))) := by
    ext ⟨x,j⟩; simp [eq_comm]
  rw [he,card_product,card_singleton,mul_one,card_univ]

theorem volume (S : ι → ℕ) [∀ i, NeZero (S i)] (p : ℕ) :
    Fintype.card (Knot S p) = Fintype.card (Point S) * (Fintype.card ι*p+1) := by
  simp [Knot,Fintype.card_option]

theorem upper_size (S : ι → ℕ) [∀ i, NeZero (S i)] (p : ℕ) :
    (middle S p).card = Fintype.card (Point S) * (Fintype.card ι*p) := by
  have he := card_add_card_compl (middle S p)
  rw [volume,lower_size,Nat.mul_succ] at he
  omega

end Medial

end Exciton
