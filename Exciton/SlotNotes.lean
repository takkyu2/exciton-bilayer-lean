module

public import Exciton.SlotFace
public import Exciton.CoupledNotes

/-! The heat generator on each face is a scalar plus a charge-neutral combination of two-letter products. -/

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

open Coupled
variable {i₃ i₄ : Rack d s r} {σ τ : Board s r N}

variable (h : Wide s r) (hu : 0 < U) (hw : 0 < w)

open Desk
variable (hN : ∀ i, 3 ≤ N i) (ρ : Axis d → ℝ)

variable {a₄ F : ℝ} {ζ : ℂ}

open scoped Kronecker ComplexConjugate ComplexOrder
variable {κ : ℝ}

def phaseStep (s r : ℕ) (ρ : Axis d → ℝ) (v : Reach d) :=
  Virtual.phase (-((side s r v.val.1:ℝ) * ρ v.val.1))

def facePrice (v : Reach d) :=
  (Virtual.offset (connected h hu hw d v.val.2.1) (connected h hu hw d v.val.2.2)
    (wins d s r) (wins d s r) (links h v.val.2.1 v.val.2.2 v.val.1) 1).re

def rate (v : Reach d) := actualJ h hu hw v.val.2.1 v.val.2.2 v.val.1

theorem face_present (v : Reach d) :
    links h v.val.2.1 v.val.2.2 v.val.1 ≠ 0 := by
  obtain ⟨x,y,he⟩ := face_reached h _ v.property
  intro hn
  have ht := congrFun (congrFun hn x) y
  rw [links,Matrix.of_apply,ite_eq_left he,Matrix.zero_apply] at ht
  exact one_ne_zero ht

theorem face_parts (v : Reach d) :
    crossBlock h hu hw ρ v = (facePrice h hu hw v:ℂ) • 1 + (rate h hu hw v:ℂ) •
      between (Fan.count (Arm d) r) v.val.2.1 v.val.2.2
        (curved (Fan.count (Arm d) r) (phaseStep s r ρ v)) := by
  let k := connected h hu hw d v.val.2.1
  let l := connected h hu hw d v.val.2.2
  let f := wins d s r
  have hh := edge_law k l f (count_width (Arm d) s r) (face_present h v) (phaseStep s r ρ v)
  have hf := offset_real k l f f (face_present h v) 1
  have hj := (Complex.pos_iff.mp (bond_pos k l f f (face_present h v))).2
  have hr (w : ℂ) (hw : w.im = 0) : (w.re:ℂ) = w := Complex.ext rfl hw.symm
  have ho : ((facePrice h hu hw v):ℂ) = _ := hr _ (Complex.conj_eq_iff_im.mp hf)
  have hb : ((rate h hu hw v):ℂ) = _ := hr _ hj.symm
  rw [ho,hb,crossBlock,show (faceBlock h hu hw ρ v).submatrix (armPair d s r) (armPair d s r) =
    _ from hh,map_add,map_smul,map_smul,between_one]

def strengthAt (a κ : ℝ) (v : Reach d) := coupling a U (rate h hu hw v) κ

theorem normalized_face (a : ℝ) (hk : κ ≠ 0) (v : Reach d) :
    ((-a*U:ℝ):ℂ) • crossBlock h hu hw ρ v =
    (((-a*U:ℝ):ℂ) * facePrice h hu hw v) • 1 +
    noteOp (Fan.count (Arm d) r) v.val.2.1 v.val.2.2 κ (strengthAt h hu hw a κ v) (phaseStep s r ρ v) := by
  rw [face_parts,smul_add,smul_smul,Coupled.normalize _ _ _ _ _ _ _ hk]
  rfl

end Atlas

end Exciton
