module

public import Exciton.BorealZone

/-! A spatial weight that is constant on each tested star commutes with the local projection. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas
set_option backward.isDefEq.respectTransparency false

open Torus Glaze
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s h m n : ℕ} {A : ι → ℝ} {u v : Point N → ℝ}

variable {p q w : Wind N} {k : Slot ι} {S T : Finset (Point N)}
    {X Y Z : Wind N →ₗ[ℝ] Wind N} {l b : List (Wind N)}


def Flat (S : Finset (Point N)) (u : Point N → ℝ) :=
  ∀ x ∈ S, ∀ i, u (x+Torus.unit N i) = u x ∧ u (x-Torus.unit N i) = u x

section
omit [∀ i, NeZero (N i)] [Fintype ι]

theorem Flat.mono (h : Flat S u) (hs : T ⊆ S) : Flat T u := fun x hx => h x (hs hx)

theorem Flat.inv (h : Flat S u) : Flat S (fun x => (u x)⁻¹) :=
  fun x hx i => ⟨congrArg Inv.inv (h x hx i).1,congrArg Inv.inv (h x hx i).2⟩

theorem Flat.closed (h : Flat S u) (hx : x ∈ S) (hp : ClosedAt A p x) :
    ClosedAt A (weight u p) x := by
  have h₁ (i : ι) := (h x hx i).1
  constructor
  · intro i j
    have he := (hp.smul (u x)).1 i j
    simp only [fd,mainCol,col_weight,h₁]
    exact he
  intro k i
  simp only [fd,col_weight,h₁]
  exact (hp.smul (u x)).2 k i

end

omit [∀ i, NeZero (N i)] in
theorem Flat.div (h : Flat S u) (hx : x ∈ S) (A : ι → ℝ) (p : Wind N) :
    divg A (weight u p) x = u x * divg A p x := by
  have h₁ (i : ι) := (h x hx i).2
  simp only [divg,bd,mainCol,col_weight,h₁,← mul_sub,mul_sum,mul_left_comm (u x)]

omit [∀ i, NeZero (N i)] in
theorem Flat.still (h : Flat S u) (A : ι → ℝ) (p : Wind N) (hp : p ∈ Boreas.still A S) :
    weight u p ∈ Boreas.still A S :=
  fun x hx => ⟨h.closed hx (hp x hx).1,by rw [h.div hx,(hp x hx).2,mul_zero]⟩

theorem Flat.contract (h : Flat S u) (A : ι → ℝ) (p : Wind N) :
    ‖weight u (projected A S p)‖ ≤ ‖weight u p‖ :=
  screen_contract (weight_sym u) (h.still A) p

end Exciton.Boreas
