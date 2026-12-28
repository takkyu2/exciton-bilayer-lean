module

public import Exciton.Pad

/-! The local spectral gap survives arbitrary extra modes and the fermionic change of coordinates. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y Z E R : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype E] [Fintype R]
    {p : X → Z} {q : Y → Z} {x x' : X} {y y' : Y} {z z' : Z}
    {g : Net X E} {f : Net Y R} {m n : ℕ} {U γ : ℝ}
    {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}
variable {e : X ⊕ Y ≃ Z} {M : Change X Y Z}

open scoped MatrixOrder

theorem pad_well {A P : Mat (Fock X)} (h : Well A P γ) (Y : Type) [Fintype Y] [DecidableEq Y] :
    Well (pad Y A) (pad Y P) γ := by
  refine ⟨?_,⟨?_,?_⟩,?_,h.pos,?_⟩
  · rw [IsHermitian,pad_adj,h.adj.eq]
  · rw [IsHermitian,pad_adj,h.cut.adj.eq]
  · rw [← pad_mul,h.cut.square]
  · rw [← pad_mul,h.low]
    simp [pad,lace]
  have hg := ((Matrix.le_iff.mp h.gap).kronecker
    (PosSemidef.one (n:=Fock Y))).submatrix (shuffle X Y)
  change (pad Y (A-γ • (1-P))).PosSemidef at hg
  rwa [pad_sub,pad_real,pad_sub,pad_one,← Matrix.le_iff] at hg

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A P : Mat I} {B Q : Mat J} {W : Matrix I J ℂ}

omit [DecidableEq I] in
theorem faithful (hw : Wᴴ * W = 1) (ha : Through W A B) (hp : Through W A Q) : B = Q :=
  (closed hw ha).symm.trans (closed hw hp)

theorem carry (h : Well A P γ) (hw : Wᴴ * W = 1)
    (ha : Through W A B) (hp : Through W P Q) : Well B Q γ := by
  refine ⟨(closed hw ha) ▸ corner_adj h.adj W,⟨(closed hw hp) ▸ corner_adj h.cut.adj W,?_⟩,
    ?_,h.pos,?_⟩
  · have ht := hp.mul hp
    rw [h.cut.square] at ht
    exact faithful hw ht hp
  · have ht := ha.mul hp
    rw [h.low] at ht
    exact faithful hw ht .zero
  have he := (Matrix.le_iff.mp h.gap).conjTranspose_mul_mul_same W
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,
    Matrix.sub_mul,Matrix.mul_one,hw] at he
  change (corner W A - γ • (1-corner W P)).PosSemidef at he
  rwa [closed hw ha,closed hw hp,← Matrix.le_iff] at he


end Embed

end Exciton
