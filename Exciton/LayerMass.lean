module

public import Exciton.ContactPhysical

/-! Exact eigenvalues of the physical particle and hole counts on product weights. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y E R : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype E] [Fintype R] {g : Net X E} {f : Net Y R}
    {m n : ℕ} {U : ℝ} {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}
    {M : Mat (Fixed X m)} {P : Mat (Fixed Y n)}
    {N : Mat (Fixed X (m+1))} {Q : Mat (Fixed Y (n+1))}

variable {V : Major X Y}

theorem Reorder.mass (h : Reorder V) :
    Through V (counter X Y 1 1) (Magnet.mass (X ⊕ Y)) := by
  simp only [counter,countField,fees,Magnet.mass]
  apply Through.sum
  rintro (x|y) _ <;> simp only [Sum.elim_inl,Sum.elim_inr,one_smul] <;> exact h.hop ..

theorem Reorder.layers (h : Reorder V) (b : Bool) :
    Through (twoLayer V) (Virtual.layers X Y b) (species (Magnet.mass (X ⊕ Y)) b) := by
  cases b
  · exact channel_push h.mass .one
  exact channel_push .one h.mass

theorem Reorder.adjoint_layers (h : Reorder V) (b : Bool) :
    Through (twoLayer V)ᴴ (species (Magnet.mass (X ⊕ Y)) b) (Virtual.layers X Y b) := by
  have hm : (Magnet.mass (X ⊕ Y)).IsHermitian := by
    simp [Magnet.mass,IsHermitian,conjTranspose_sum]
  exact through_adjoint (h.layers b) (species_adj (count_hermitian ..) b) (species_adj hm b)

theorem layer_counts (M : Mat (Fixed X m)) (P : Mat (Fixed Y n)) (b : Bool) :
    layers X Y b *ᵥ population M P = ((m+n:ℕ):ℂ) • population M P := by
  have he := dock_counter (X:=X) (Y:=Y) m n 1 1
  rw [one_mul,one_mul,← Nat.cast_add,← Complex.coe_smul,Complex.ofReal_natCast] at he
  unfold Through at he
  cases b <;>
    simp only [layers,species,Bool.false_eq_true,ite_true,ite_false,population,
      mulVec_mulVec,channel_mul,he,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one,
      channel_left,channel_right,map_natCast,smul_mulVec]

theorem mass_diag (X : Type) [Fintype X] [DecidableEq X] :
    Magnet.mass X = diagonal fun s : Finset X => (s.card:ℂ) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [Magnet.mass,Matrix.sum_apply,singleHop_diag]
  simp [Magnet.mass,Matrix.sum_apply,singleHop_diag,hij]

def kind (b : Bool) (i : Fock X) := if b then i.2.card else i.1.card

theorem species_diag (X : Type) [Fintype X] [DecidableEq X] (b : Bool) :
    species (Magnet.mass X) b = diagonal fun i : Fock X => (kind b i:ℂ) := by
  ext ⟨x,y⟩ ⟨u,v⟩
  cases b <;> by_cases hx : x = u <;> by_cases hy : y = v <;>
    simp [kind,species,channel,kroneckerMap_apply,mass_diag,hx,hy]


end Virtual

end Exciton
