module

public import Exciton.PairBasis

/-! Local matrices with compatible parity strings commute across disjoint islands. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y Z E R : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype E] [Fintype R]
    {p : X → Z} {q : Y → Z} {x x' : X} {y y' : Y} {z z' : Z}
    {g : Net X E} {f : Net Y R} {m n : ℕ} {U γ : ℝ}
    {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}
variable {e : X ⊕ Y ≃ Z} {M : Change X Y Z}

variable {δ θ : ℝ} {N : Major X Y} {s : X ⊕ Y → Z}
variable {V W S T : View X Z} {A : Mat (Fock X)} {B : Mat (Fock Z)}
variable {K K' : Change X Y Z} {D : Mat (Fock Y)}
variable {F : Matrix (Both X Y) (Fock Z) ℂ}

theorem pair_commute (hp : Function.Injective p) (hq : Function.Injective q)
    (he : Function.Injective (Sum.elim p q)) (h : Compatible A D) (k : Compatible Aᴴ Dᴴ) :
    Commute (ship hp A) (ship hq D) := by
  obtain ⟨V,ht,hv,_⟩ := pair_basis he
  have hh := rebuild ht (fun r => (hv r).takes hp hq h)
  have hk := congrArg Matrix.conjTranspose (rebuild ht fun r => (hv r).takes hp hq k)
  simp only [ship_adj,conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_sum,
    corner,lace,conjTranspose_submatrix,conjTranspose_kronecker,Matrix.mul_assoc] at hk
  simp only [corner,lace,Matrix.mul_assoc] at hh
  exact hh.trans hk.symm

omit [Fintype X] [DecidableEq X] in
theorem even_second (h : ∀ s : Fock X, Commute (shade Y s) D) : Compatible A D :=
  fun _ r _ => h r

omit [Fintype X] [DecidableEq X] in
theorem even_adj (h : ∀ s : Fock X, Commute (shade Y s) D) :
    ∀ s : Fock X, Commute (shade Y s) Dᴴ := by
  intro s
  have ht := congrArg Matrix.conjTranspose (h s).symm.eq
  rw [conjTranspose_mul,conjTranspose_mul,(shade_adj _).eq] at ht
  exact ht

theorem even_commute (hp : Function.Injective p) (hq : Function.Injective q)
    (he : Function.Injective (Sum.elim p q)) (h : ∀ s : Fock X, Commute (shade Y s) D)
    (A : Mat (Fock X)) : Commute (ship hp A) (ship hq D) :=
  pair_commute hp hq he (even_second h) (even_second (even_adj h))


end Embed

end Exciton
