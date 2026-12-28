module

public import Exciton.LustreFactor
public import Exciton.UmberBranch
public import Exciton.LustreMeasure

/-! A single exact representation for both particle numbers, the blank and all two-cell readings. -/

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
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b : Bool}

variable {a a' : Arm d} {k k' : Fin (len s r)} {j₀ j₁ : Fin (2*r)}
  {t v : ℤ} {x y : Wood d s r}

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

open Layout Thermal Ribbon Expansion
variable {δ : BayPair h hu hw N → ℝ} {z z' : ℂ} {β τ₀ a : ℝ}
  {S R : Finset (Place s r N)} {I : Finset (BayPair h hu hw N)}
  {M : Mat (Fock (Sites s r N))} {J : Mat (Fock (Sites s r N) × Board s r N)}

open Partitioned Clockwork Filter Topology
variable {Q Q' B B' : Finset (Point N)} {n₀ : ℕ} {l₀ : List (Event N)}
    {θ : Point N → ℂ} {C : Point N → Option Letter}

namespace Tide
open Glide Reservoir
variable {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
variable (P : Tide h hu hw N)
variable {K ε η γ : ℝ} {θ₀ : Point N → ℂ} {ψ z₀ : ℂ}

variable {φ : Point N → ℂ}

open Knots
variable {i : Point N} {k₀ : ℕ}

variable {j : Point N} {x y x' y' : ℂ}

variable {b₁ b₂ b₃ : Bool}

variable {t₀ : Point N → ℝ}


variable {tol : ℝ}

namespace Settings
variable {P : Tide h hu hw N} (q : P.Settings K ε η γ)
include q
include hN



theorem joint_angles (hs : 128*(1+Real.pi*P.W) ≤ γ*Fintype.card (Point N))
    (hg : 4*γ ≤ 1/1000000) (he : 10^27*γ ≤ tol) (b₁ b₂ : Bool) :
    JointAngles (N:=N) (side s r) P.coupling P.ρ tol
      (density h hu hw P.ρ P.m P.β P.v P.κ₀)
      (fun i j t => (detected h hu hw P.ρ P.m P.β P.v P.κ₀ i j b₁ b₂ (realLift t)).re) := by
  let n := Fintype.card (Sites s r N) + 1
  have hn : Fintype.card (Sites s r N) < n := Nat.lt_succ_self _
  let : NeZero n := ⟨(Nat.zero_lt_of_lt hn).ne'⟩
  let A := area (Fintype.card (Point N)) (Real.pi*P.W)
  have ha : 0 < A := area_pos (by positivity) (q.profile_real hN 0 room_zero).arc_radius
  have hb := breadth_positive q.span
  have hc := q.mass_pos hN
  let d₀ := Real.exp (P.β*(building h hu hw N).offset)
  have hd : 0 < d₀ := Real.exp_pos _
  let α := (n:ℝ)*breadth P.W
  have hl : 0 < α := mul_pos (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn)) hb
  let H := fun (l : Fin n) (t : Point N → ℝ) => (q.profile_real hN t (room_mesh l)).bottom
  refine ⟨n,inferInstance,A,P.constantMass hN/(α*d₀),ha,by positivity,H,
    fun l => P.intensity hN (mesh n l),
    fun l i t => P.indicated hN t (mesh n l) (solo i b₁ true),
    fun l j t => P.indicated hN t (mesh n l) (solo j b₂ false),
    fun l i j t => P.indicated hN t (mesh n l) (twinLetter i j b₁ b₂),
    fun l => q.intensity_estimate hN (room_mesh l) hs he,
    fun l i => ⟨q.local_mark hN (room_mesh l) hs he hg i b₁ true,
      q.local_mark hN (room_mesh l) hs he hg i b₂ false⟩,?_,
    fun hr l t => ⟨q.branch_even hN (room_mesh l) hr t,P.intensity_even hN hr (room_mesh l) t,
      fun i => ⟨P.indicated_bar hN hr (room_mesh l) t _,P.indicated_bar hN hr (room_mesh l) t _⟩,
      fun i j => P.indicated_bar hN hr (room_mesh l) t _⟩,
    q.density_branches hN hn,fun _ _ hi t =>
      congrArg Complex.re (q.pair_branches hN hn hs hi b₁ b₂ t)⟩
  exact fun l i j t => ⟨(q.twin_near hN (room_mesh l) hs t i j b₁ b₂).trans (by linarith [q.pos]),
    (q.all_pairs hN (room_mesh l) hs t i j b₁ b₂).trans
      (mul_le_mul_of_nonneg_right (by linarith [q.pos]) (by positivity))⟩

end Settings
end Tide

end Atlas

end Exciton
