module

public import Exciton.CrestAverage
public import Exciton.TrailComplete
public import Exciton.SpireFrame

/-! Simultaneous regularity of the angular layers in the chemical source. -/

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

namespace Settings
variable {P : Tide h hu hw N} (q : P.Settings K ε η γ)
include q
include hN


theorem level_real (hp : phaseRoom ψ) (t : Point N → ℝ) :
    DiscReal (fun z => P.reduced hN (noneAt N) ψ z t) := by
  simp_rw [← q.height_eq hN]
  exact (q.profile_real hN t hp).real_disk

theorem level_ring (hp : phaseRoom ψ) (i : Point N) (B : Finset (Point N))
    (k : ℕ) (t : Point N → ℝ) (c : ℝ) :
    DiscReal (fun z => annulus (P.reduced hN (noneAt N) ψ z) Torus.distance i B k t c) := by
  have hf (S : Finset (Point N)) :
      DiscReal (fun z => restored (P.reduced hN (noneAt N) ψ z) i S t c) :=
    (q.level_real hN hp _).sub (q.level_real hN hp _)
  cases k
  · exact hf _
  exact (hf _).sub (hf _)

theorem branch_round (hp : phaseRoom ψ) (i : Point N) (B : Finset (Point N)) (k : ℕ) :
    Round (P.reduced hN (noneAt N) ψ) Torus.distance i B k (haloCost γ k) := by
  refine ⟨fun z hz => q.regular hN none_clear hp (by simpa),fun c => ?_⟩
  have hi := q.cheap k
  have he (z) (hz : ‖z‖ ≤ 2) :
      logged (rim (P.atlasField hN (noneAt N) ψ z) i B c k) =
        fun t => annulus (P.reduced hN (noneAt N) ψ z) Torus.distance i B k t c :=
    funext fun t => (q.living hN none_clear hp hz).rim_value i B c k t
  have ht := q.pos
  refine ⟨by unfold haloCost; positivity,fun t => q.level_ring hN hp i B k t c,?_,?_⟩
  · intro z hz t
    have hh := ((q.living hN none_clear hp hz).on_rim i B c k).read_bound
      (b₀:=haloCost γ k) (by linarith) (q.rim_bound hN none_clear hp hz i B c k) t
    rw [he z hz] at hh
    exact hh
  intro z hz
  rw [← he z hz]
  exact ((q.living hN none_clear hp hz).on_rim i B c k).flat hi
    (q.rim_bound hN none_clear hp hz i B c k)

end Settings
end Tide

end Atlas

end Exciton
