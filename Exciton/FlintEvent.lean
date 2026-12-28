module

public import Exciton.FlintBoard

/-! Every clock activation carries the inverse of the scalar phase of its readout. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

open Grove Grove.Fan Torus Magnet Cold Embed Spread Fermi Virtual Coupled Desk
open Layout Thermal Ribbon Expansion Partitioned Clockwork Filter Topology
open scoped Kronecker ComplexConjugate ComplexOrder
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {N : Axis d → ℕ} [∀ i, NeZero (N i)]
    {U w : ℝ} {h : Wide s r} {hu : 0 < U} {hw : 0 < w}

open Reservoir
namespace Rime

open Flint Helix
variable (a : Point N → ℝ) {o : Point N} {i : BlockId s r N} {j : Rack d s r}
    {κ t F : ℝ} {x y z : ℂ} {O : Finset (Point N)} {θ : BlockId s r N → ℂ}
    {l : List (Event N)} {n : ℕ} {S : Finset (Beats (Event N) n)}

def phaseAtCell (a : Point N → ℝ) (e : Event N) (o : Point N) :=
  Tide.gain ((2*a o:ℝ):ℂ) (hear o e)

def share (a : Point N → ℝ) (e : Event N) : BlockId s r N → ℂ
  | .inl o => phaseAtCell a e o
  | .inr _ => 1

omit [∀ i, NeZero (N i)] in
theorem initial (κ : ℝ) (t : ℂ) (θ : BlockId s r N → ℂ) (i : BlockId s r N) :
    rotate (charges a i) (initialRead κ (noneAt N) t θ i) =
      initialRead κ (noneAt N) t (move a θ) i := by
  rw [initialRead,initialRead,cutTag,cutTag,times,times,numberTag,Flint.diag]
  rcases i with o|⟨o,j⟩
  · simp only [observe,noneAt,silent,reader]
    rw [Flint.one,show rotate (charges a (.inl o)) (Coupled.rotor (Fan.count (Arm d) r) κ (θ (.inl o))) =
        Coupled.rotor (Fan.count (Arm d) r) κ (move a θ (.inl o)) by
          rw [spine a o,rotor_roll]; rfl]
  simp [observe,reader]

theorem silent_step (m : ℕ) (κ : ℝ) (z : ℂ) (p : Option Letter) :
    Tide.gain z p • roll Coupled.level z (silent m κ p) = silent m κ p := by
  cases p with
  | none => rw [Tide.gain,silent,Helix.identity,one_smul]
  | some p =>
    rw [Tide.gain,silent,Helix.pure z (Letter.grade m κ p).range,smul_smul,composition]
    simp [Coupled.phase]

omit [∀ (i : Axis d), NeZero (N i)] in
theorem active (hN : ∀ i, 3 ≤ N i) (κ : ℝ) (e : Event N) (i : BlockId s r N) :
    share a e i • rotate (charges a i) (shoot s r κ e i) = shoot s r κ e i := by
  rcases i with o|⟨o,j⟩
  · change phaseAtCell a e o • rotate (charges a (spineId s r o)) (shoot s r κ e (spineId s r o)) =
      shoot s r κ e (spineId s r o)
    rw [shoot_local hN,spine]
    exact silent_step ..
  change (1:ℂ) • rotate (charges a (bankId o j)) (shoot s r κ e (bankId o j)) = _
  rw [shoot_clear,Flint.one,one_smul]

end Rime

end Atlas
end Exciton
