module

public import Exciton.NacreReflect
public import Exciton.NacreReal
public import Exciton.PearlArc

/-! Each arc supplies its own real, strictly positive angular weight. -/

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

theorem read_reflect (t : Point N → ℝ) (hp : phaseRoom ψ) (z : ℂ) :
    conj (readSource h hu hw P.ρ P.β P.v P.κ₀ P.m (realLift t) (noneAt N) z ψ) =
      readSource h hu hw P.ρ P.β P.v P.κ₀ P.m (realLift t) (noneAt N) (conj z) ψ := by
  simp only [read_tag,reading,word_blank,Matrix.mul_one]
  exact (building h hu hw N).heat_reflect (assign h hu hw N) (routes h hu hw N)
    (cellAngle h hu hw N P.ρ) P.β P.v
    (full_meter_real h hu hw P.κ₀ (by simp [realLift]))
    (inter_meter h hu hw P.κ₀ (realLift t)) P.m z hp.1

theorem profile_reflect (t : Point N → ℝ) (hp : phaseRoom ψ) (z : ℂ) :
    conj (P.line hN (realLift t) (noneAt N) ψ z) =
      P.line hN (realLift t) (noneAt N) ψ (conj z) := by
  rw [P.none_line,profile,profile,map_div₀,P.read_reflect t hp]
  simp only [map_add,map_div₀,Complex.conj_ofReal,radius]

namespace Settings
variable {P : Tide h hu hw N} (q : P.Settings K ε η γ)
include q
include hN


theorem arc_weight (hp : phaseRoom ψ) (t : Point N → ℝ)
    (hs : 128*(1+Real.pi*P.W) ≤ γ*Fintype.card (Point N)) :
    0 < P.sectorArc hN t ψ (noneAt N) :=
  (q.profile_real hN t hp).arc_strict (q.profile_pos hN t hp) (P.profile_reflect hN t hp) hs

end Settings
end Tide

end Atlas

end Exciton
