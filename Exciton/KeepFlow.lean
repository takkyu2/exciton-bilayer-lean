module

public import Exciton.CounterFlow

/-! The original canonical Hamiltonian is an exact block of the centered counterflow matrix. -/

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

theorem centeredFlow_counts (hg : Proper g) (U : ℝ) (A : E → ℝ) :
    Conserves counts (centeredFlow g U A) := by
  have hop (x y : X) : Conserves Finset.card (singleHop x y) := fun _ _ => singleHop_preserves
  have hh (x y : X) : Conserves counts (liftField (singleHop x y)) :=
    ((hop x y).cross (.one _)).add ((Conserves.one _).cross (hop x y))
  have hw : Conserves counts (motion g A) := by
    apply Conserves.sum
    intro i a b he
    exact hh (g.dst i) (g.src i) a b (by intro hz; simp [hz] at he)
  rw [centeredFlow_eq hg]
  exact ((Conserves.sum fun i => ((hh i i).smul _).sub
    ((hop i i).cross (hop i i))).smul _).sub (hw.add hw.adj)

theorem centeredFlow_block (g : Net X E) (m : ℕ) (U : ℝ) (A : E → ℝ) :
    block m (centeredFlow g U A) = H g m U A (-A) := by
  have hb (C D : Mat (Fock X)) : block m (C-D) = block m C - block m D := rfl
  rw [centeredFlow,hb,block_smul,bias,hb,block_kron,block_kron,mass_compress,sub_one,
    smul_kronecker,kronecker_smul,sub_self,smul_zero,sub_zero]
  rfl

theorem keep_slot {A : Mat (Fock X)} (ha : Conserves counts A) (m : ℕ) :
    Through (slot m) A (block m A) := by
  rw [Through]
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [slot,of_apply,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
  by_cases hc : counts i = (m,m)
  · let a : Sector X m := (⟨i.1,congrArg Prod.fst hc⟩,⟨i.2,congrArg Prod.snd hc⟩)
    have he : i = embed m a := rfl
    simp [he,(Orbital.embed_inj m).eq_iff,block]
  have hz : A i (embed m j) = 0 := by
    by_contra hn
    exact hc ((ha _ _ hn).trans (Prod.ext j.1.property j.2.property))
  have hs (k : Sector X m) : i ≠ embed m k := by
    rintro rfl
    exact hc (Prod.ext k.1.property k.2.property)
  simp [hs,hz]

theorem through_flow (hg : Proper g) (m : ℕ) (U : ℝ) (A : E → ℝ) :
    Through (slot m) (centeredFlow g U A) (H g m U A (-A)) := by
  rw [← centeredFlow_block]
  exact keep_slot (centeredFlow_counts hg U A) m

theorem slot_unit (m : ℕ) : (slot (X:=X) m)ᴴ * slot (X:=X) m = 1 := by
  rw [← dock_slot]
  exact channel_orth (dock_unit _) (dock_unit _)


end Virtual

end Exciton
