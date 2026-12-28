module

public import Exciton.SlotSum
public import Exciton.DeskTilt

/-! The tilted local terms are exactly the two-tree generator and the graph generators for each reservoir register. -/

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

def driver (a : ℝ) (t : ℂ) (j : BlockId s r N) : Mat (Register j) :=
  (-a*U) • onBoard h hu hw j + Desk.field (loadAt j) t

omit [∀ (i : Axis d), NeZero (N i)] in
theorem tree_driver (o : Point N) (a F : ℝ) :
    driver h hu hw a (↑(a*F)) (spineId s r o) = (motif d).program s r hw hu a F := by
  rw [← reroute h hu hw d a F]
  change (-a*U) • mirrorOp h hu hw d + Desk.field _ _ =
    (-a*U) • mirrorOp h hu hw d + (a*F) • mag (Fan.count (Arm d) r)
  refine congrArg ((-a*U) • mirrorOp h hu hw d + ·) ?_
  ext i j
  rw [Desk.field,diagonal_apply,Matrix.smul_apply,mag_entry]
  split
  · simp only [loadAt,Coupled.coord,Complex.real_smul]
    push_cast
    ring
  simp

omit [∀ (i : Axis d), NeZero (N i)] in
theorem tray_driver (o : Point N) (a : ℝ) (t : ℂ) (i : Rack d s r) :
    driver h hu hw a t (bankId o i) = Reservoir.generator (beginAt i) (endAt i) a +
      Desk.field Reservoir.ordinate t := by
  unfold driver
  exact congrArg (· + Desk.field Reservoir.ordinate t)
    (Atom.generator_eq (isolated_ok hu) (isolated_ok hu) (beginAt i) (endAt i) a)

theorem driver_total (a : ℝ) (t : ℂ) :
    sumLocal (driver (N:=N) h hu hw a t) =
    (-a*U) • sumLocal (onBoard (N:=N) h hu hw) + Desk.field boardCharge t := by
  unfold driver boardCharge
  rw [sum_both,sum_scale,total_field]

end Atlas

end Exciton
