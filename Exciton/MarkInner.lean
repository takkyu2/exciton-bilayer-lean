module

public import Exciton.MarkedPair

/-! Compute every nonzero marked matrix element from the physical local ladder factors. -/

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

omit [DecidableEq X] [DecidableEq Y] in
theorem weave_inner (u v : Fock X → ℂ) (a b : Fock Y → ℂ) :
    star (weave u a) ⬝ᵥ weave v b = (star u ⬝ᵥ v) * (star a ⬝ᵥ b) := by
  let f (i : Fock X × Fock Y) := star (u i.1) * v i.1 * (star (a i.2) * b i.2)
  calc
    _ = ∑ i, f i := by
      apply Fintype.sum_equiv (shuffle X Y)
      rintro ⟨⟨i,j⟩,⟨k,l⟩⟩
      simp only [weave,Pi.star_apply,star_mul,f,shuffle,Equiv.prodProdProdComm_apply]
      ring
    _ = _ := by
      rw [Fintype.sum_prod_type,dotProduct,dotProduct,Finset.sum_mul]
      simp only [f,Pi.star_apply,Finset.mul_sum]

theorem plant_inner (u v : Sector X m → ℂ) :
    star (plant u) ⬝ᵥ plant v = star u ⬝ᵥ v := by
  rw [plant,plant,inner_swap,mulVec_mulVec,channel_orth (dock_unit _) (dock_unit _),one_mulVec]

theorem mark_inner (x : X) (y : Y) (M : Mat (Fixed X m)) (Q : Mat (Fixed Y (n+1)))
    (N : Mat (Fixed X (m+1))) (P : Mat (Fixed Y n)) :
    star (population N P) ⬝ᵥ mark x y *ᵥ population M Q =
      localPair M N x * conj (localPair P Q y) := by
  rw [mark_apply,population_eq,weave_inner,plant_inner,plant_inner]
  unfold localPair
  rw [← inner_swap]
  congr 1
  simp [dotProduct,mul_comm]

def probeEntry (L : Finset X) (O' : Finset Y) (p q : ℂ) (a b m n : ℕ) :=
  if a = m+1 ∧ n = b+1 then (p * (rung L m:ℂ)) * conj (q * (rung O' b:ℂ)) else 0

def probeLaw (h : Connected g U) (k : Connected f U) (hx : Lᶜ.card < L.card)
    (hy : O'ᶜ.card < O'.card) (x : X) (y : Y) : Mat (Spins L O') :=
  Matrix.of fun i j => probeEntry L O' (port h hx x) (port k hy y)
    i.1.val i.2.val j.1.val j.2.val


end Virtual

end Exciton
