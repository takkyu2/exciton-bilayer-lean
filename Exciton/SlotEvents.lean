module

public import Exciton.SlotTilt
public import Exciton.SlotNotes

/-! Each face generator is an additive constant and three signed elementary tensors of normalized letters. -/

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

abbrev Event (N : Axis d → ℕ) := Point N × Reach d × Note

def play (s r : ℕ) (κ : ℝ) (o : Point N) (x : Letter) :=
  localize Register (spineId s r o) (Letter.value (Fan.count (Arm d) r) κ x)

def shoot (s r : ℕ) [NeZero s] [NeZero r] (κ : ℝ) (e : Event N) (i : BlockId s r N) : Mat (Register i) :=
  play s r κ e.1 (firstLetter e.2.1.val.2.1 e.2.2) i *
  play s r κ (tip (e.1,e.2.1.val.1)) (lastLetter e.2.1.val.2.2 e.2.2) i

def multiplier (a κ : ℝ) (v : Reach d) (k : Note) :=
  tone (strengthAt h hu hw a κ v) (phaseStep s r ρ v) k

include hN in
theorem shoot_product (κ : ℝ) (o : Point N) (v : Reach d) (k : Note) :
    joint Register (spineId s r o) (spineId s r (tip (o,v.val.1)))
      (Letter.value (Fan.count (Arm d) r) κ (firstLetter v.val.2.1 k) ⊗ₖ
        Letter.value (Fan.count (Arm d) r) κ (lastLetter v.val.2.2 k)) =
    tensor (shoot s r κ (o,v,k)) := by
  have ho : spineId s r o ≠ spineId s r (tip (o,v.val.1)) := fun e =>
    moved hN o v.val.1 (Sum.inl.inj e.symm)
  rw [joint_tensor ho,insertAt,insertAt,tensor_mul]
  rfl

include hN in
theorem outer_events (a : ℝ) (hk : κ ≠ 0) (o : Point N) (v : Reach d) :
    (-a*U) • outerOp h hu hw ρ o v =
      (((-a*U:ℝ):ℂ)*facePrice h hu hw v) • 1 +
      ∑ k : Note, multiplier h hu hw ρ a κ v k • tensor (shoot s r κ (o,v,k)) := by
  have ho : spineId s r o ≠ spineId s r (tip (o,v.val.1)) := fun e =>
    moved hN o v.val.1 (Sum.inl.inj e.symm)
  rw [outerOp,← Complex.coe_smul,← map_smul,normalized_face h hu hw ρ a hk,
    map_add,map_smul,joint_one ho,noteOp,map_sum]
  simp only [map_smul,shoot_product hN,multiplier]

end Atlas

end Exciton
