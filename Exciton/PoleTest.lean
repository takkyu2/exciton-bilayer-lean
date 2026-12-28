module

public import Exciton.Sea
public import Exciton.WellInverse

/-! The return coefficient on a saturated endpoint can be tested against one charged solution of the compressed equation. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Fermi

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {X I J E : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype E] {g : Net X E} {L : Finset X}
    {x y z : X} {U t b γ a : ℝ} {A B C P : Mat I} {K M N : Mat (Finset X)} {H : Mat (Fock X)}

variable {W D T S R Y V F : Mat I} {c r ε : ℝ}


/-- All identities are on the free subspace selected by P and a sector S. -/
structure Test (P W S V T : Mat I) (a : ℝ) : Prop where
  range : P*T = T
  solve : P*W*T*P*S = P*V*P*S
  value : P*Vᴴ*T*P*S = a • (P*S)

omit [DecidableEq I] in
theorem Test.evaluate (ht : Test P W S V T a) (hp : Cut P) (hw : W.IsHermitian)
    (hd : Cut D) (h₁ : P*D = D) (h₂ : S*D = D)
    (hy : P*Y = Y) (he : P*W*Y = P*V*D) :
    D * Vᴴ * Y = a • D := by
  have hs := congrArg (· * D) ht.solve
  have hc := congrArg (· * D) ht.value
  simp only [Matrix.mul_assoc,h₂,h₁,Matrix.smul_mul] at hs hc
  have hh : D*P = D := by
    simpa only [conjTranspose_mul,hp.adj.eq,hd.adj.eq] using congrArg Matrix.conjTranspose h₁
  have ht' : (P*V*D)ᴴ * (T*D) = a • D := by
    rw [conjTranspose_mul,conjTranspose_mul,hd.adj.eq,hp.adj.eq,
      Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc P,ht.range]
    calc
      _ = D * (P * (Vᴴ * (T*D))) := by rw [← Matrix.mul_assoc D P,hh]
      _ = _ := by rw [hc,Matrix.mul_smul,hd.square]
  have hf := congrArg Matrix.conjTranspose ht'
  rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_smul,star_trivial,hd.adj.eq] at hf
  have hl : (T*D)ᴴ * P = (T*D)ᴴ := by
    have hu : P * (T*D) = T*D := by rw [← Matrix.mul_assoc,ht.range]
    simpa only [conjTranspose_mul,hp.adj.eq] using congrArg Matrix.conjTranspose hu
  have hq : P*V*D = P*W*(T*D) := by simpa only [Matrix.mul_assoc] using hs.symm
  calc
    _ = (P*V*D)ᴴ * Y := by
      simp only [conjTranspose_mul,hd.adj.eq,hp.adj.eq,Matrix.mul_assoc,hy]
    _ = (T*D)ᴴ * (P*W*Y) := by
      rw [hq,conjTranspose_mul,conjTranspose_mul P W,hw.eq,hp.adj.eq,Matrix.mul_assoc,
        Matrix.mul_assoc W,hy,Matrix.mul_assoc P W,← Matrix.mul_assoc (T*D)ᴴ P,hl]
    _ = _ := by rw [he,hf]

end Fermi

end Exciton
