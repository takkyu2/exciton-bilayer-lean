module

public import Exciton.SlotBank
public import Exciton.SlotFace

/-! The counterflow spin matrix on a rectangular array equals the sum of register generators and the physical face terms. -/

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

abbrev spineId (s r : ℕ) (o : Point N) : BlockId s r N := .inl o

def outerOp (o : Point N) (v : Reach d) :=
  Desk.joint Register (spineId s r o) (spineId s r (tip (o,v.val.1))) (crossBlock h hu hw ρ v)

def spinBoard : Mat (Board s r N) :=
  chargeShift h hu hw hN • 1 + sumLocal (onBoard (N:=N) h hu hw) +
    ∑ o : Point N, ∑ v : Reach d, outerOp h hu hw ρ o v

theorem network_eq {δ : BayPair h hu hw N → ℝ} (hd : SignsAt h hu hw N δ) :
    pull (basis h hu hw N) ((building h hu hw N).network (station h hu hw N)
      (routes h hu hw N) (assign h hu hw N) δ (phaseAt h hu hw N ρ)) =
    spinBoard h hu hw hN ρ := by
  rw [compressed hd hN, map_add,map_smul,map_one,map_sum,
    Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type,spinBoard,local_terms]
  simp only [insert_mirror h hu hw hN ρ,insert_face h hu hw hN ρ,tray_terms h hu hw hN ρ]
  unfold outerOp spineId
  abel

theorem fixed_number {δ : BayPair h hu hw N → ℝ} (hd : SignsAt h hu hw N δ) (m : ℕ) (a : ℝ) :
    (building h hu hw N).spinZ m ((building h hu hw N).network (station h hu hw N)
      (routes h hu hw N) (assign h hu hw N) δ (phaseAt h hu hw N ρ)) a =
    (fixedTrace boardCharge (m-Fintype.card (Sites s r N)/2)
      (exp ((-a) • spinBoard h hu hw hN ρ))).re := by
  rw [← network_eq h hu hw hN ρ hd]
  exact Desk.physical _ _ _ _ (number_law h hu hw) _ _ _

end Atlas

end Exciton
