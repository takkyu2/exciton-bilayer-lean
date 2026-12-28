module

public import Exciton.BayTerms

/-! The exact terms for the three channel types, with all multiplicities absorbed in the face matrix. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

open Grove Grove.Fan
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b u : Bool}

variable {a a' : Arm d} {k k' : Fin (len s r)} {j₀ j₁ : Fin (2*r)}
  {p q : Spot} {t v : ℤ} {x y : Wood d s r}

open Torus
variable {i₀ i₁ : Axis d}

variable {c c' : Full d s r} {a₀ a₁ : Cell d s r}

open Magnet Cold Embed Spread
variable {U w : ℝ} {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
  {e f : Duo d s r} {l : Lone d s r}

variable {m n : Twig d s r} {j₁' : Plot d s r}

variable {i₂ : Axis d}

open Fermi Virtual

variable {N : Axis d → ℕ} [∀ i, NeZero (N i)] {o o' o₀ o₁ : Point N}
    {l' : Lone d s r}

variable {v₀ v₁ : Channel s r N} {z₀ z₁ : SmallEdge d s r}
    {a₂ a₃ : Place s r N}

variable {j₂ : BayPair h hu hw N} {g₀ : BayEdge h hu hw N} {hN : ∀ i, 3 ≤ N i}

variable (h : Wide s r) (hu : 0 < U) (hw : 0 < w) (hN : ∀ i, 3 ≤ N i) (ρ : Axis d → ℝ)

theorem as_inner (o : Point N) :
    contribution h hu hw hN ρ (.inl o) = (building h hu hw N).paired
      (treePlace s r o false) (treePlace s r o true) (innerBlock h hu hw d) := by
  rw [as_channel,mirror_table]
  simp only [source,target,Tile.orientedPhase,sub_self,Virtual.phase,Complex.ofReal_zero,
    zero_mul,Complex.exp_zero,phasedLaw,inv_one,one_pow,zero_smul,add_zero]
  rfl

theorem as_face (o : Point N) (v : Reach d) :
    contribution h hu hw hN ρ (.inr (.inl (o,v))) = (building h hu hw N).paired
      (treePlace s r o v.val.2.1) (treePlace s r (tip (o,v.val.1)) v.val.2.2)
      (faceBlock h hu hw ρ v) := by
  rw [as_channel,outer_table]
  simp only [source,target,Tile.at_tip hN]
  rfl

theorem as_atom (o : Point N) (z : SmallEdge d s r) :
    contribution h hu hw hN ρ (.inr (.inr (o,z))) = (building h hu hw N).paired
      (lonePlace o (beginAt z.1 z.2).val) (lonePlace o (endAt z.1 z.2).val)
      (atomBlock hu) := by
  rw [as_channel,atom_table]
  simp only [source,target,Tile.orientedPhase,sub_self,Virtual.phase,Complex.ofReal_zero,
    zero_mul,Complex.exp_zero,phasedLaw,inv_one,one_pow,zero_smul,add_zero]
  rfl

end Atlas

end Exciton
