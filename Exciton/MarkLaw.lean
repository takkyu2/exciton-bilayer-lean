module

public import Exciton.MarkInner

/-! The physical canonical marked trace has a fixed-sum spin numerator. -/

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
variable {V : Major X Y} {δ β b t θ : ℝ} {r : ℕ}

theorem mark_compress (h : Connected g U) (hs : Alternating g L)
    (k : Connected f U) (ks : Alternating f O') (hx : Lᶜ.card < L.card)
    (hy : O'ᶜ.card < O'.card) (x : X) (y : Y) :
    (productFrame h k L O')ᴴ * mark x y * productFrame h k L O' =
      probeLaw h k hx hy x y := by
  ext ⟨⟨a,ha⟩,⟨b,hb⟩⟩ ⟨⟨m,hm⟩,⟨n,hn⟩⟩
  rw [compress_product,probeLaw,Matrix.of_apply,probeEntry]
  dsimp only
  split
  · next he =>
      obtain ⟨rfl,rfl⟩ := he
      rw [mark_inner,pair_entry h hs (mem_Icc.mp hm).1 (mem_Icc.mp ha).2 (h.unit _) (h.unit _),
        pair_entry k ks (mem_Icc.mp hb).1 (mem_Icc.mp hn).2 (k.unit _) (k.unit _)]
  next he =>
    by_contra hz
    exact he ((graded_mark x y).forward hz)

def marker (r : ℕ) (x : X) (y : Y) :=
  block r (exciton (Sum.inl x) * (exciton (Sum.inr y))ᴴ)

theorem mark_sector (h : Connected g U) (hs : Alternating g L)
    (k : Connected f U) (ks : Alternating f O') (hx : Lᶜ.card < L.card)
    (hy : O'ᶜ.card < O'.card) (hv : Reorder V) (x : X) (y : Y) (r : ℕ) :
    (canonicalFrame h k L O' V r)ᴴ * marker r x y * canonicalFrame h k L O' V r =
      probeLaw h k hx hy x y * totaling L O' r := by
  rw [canonicalFrame,conjTranspose_mul,conjTranspose_conjTranspose,marker,
    Matrix.mul_assoc (productFrame h k L O')ᴴ (enter V r),← hv.mark x y r,
    Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc (enter V r),hv.retain,← mark_compress h hs k ks hx hy]
  simp only [Matrix.mul_assoc]

def spinNum (h : Connected g U) (k : Connected f U)
    (hx : Lᶜ.card < L.card) (hy : O'ᶜ.card < O'.card) (C : Matrix X Y ℂ)
    (δ b : ℝ) (r : ℕ) (x : X) (y : Y) :=
  (exp ((-b) • phasedLaw h k L O' C δ (phase 0)) * (probeLaw h k hx hy x y * totaling L O' r)).trace

theorem sector_num (h : Connected g U) (hs : Alternating g L)
    (k : Connected f U) (ks : Alternating f O') (hx : Lᶜ.card < L.card)
    (hy : O'ᶜ.card < O'.card) (hv : Reorder V) (C : Matrix X Y ℂ) (δ b : ℝ)
    (r : ℕ) (x : X) (y : Y) :
    (sectorKernel h k L O' C δ 0 b V r * marker r x y).trace =
      spinNum h k hx hy C δ b r x y := by
  rw [sectorKernel,spinNum,← mark_sector h hs k ks hx hy hv,
    Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm]
  simp only [Matrix.mul_assoc]


end Virtual

end Exciton
