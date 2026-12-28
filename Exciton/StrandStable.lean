module

public import Exciton.StrandLimit
public import Exciton.StrandCost
public import Exciton.ReadGaussian

/-! Locality of the normalized expansion and its limiting finite-volume reading. -/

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
namespace Scene
variable {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
variable (D : Scene h hu hw N)

open Census Fragments
variable {P P' : Finset (BayPair h hu hw N ⊕ Place s r N)}
open scoped Classical

open Reservoir Knots
variable {K ε η ε' : ℝ}

structure Certified (m : ℕ) (K ε η : ℝ) : Prop where
  signs : SignsAt h hu hw N D.δ
  match_time : D.β*D.v^2 = D.a*U
  order : Whole D.order
  center : D.centered m
  fine : Fine d s r hu hw D.a D.F K ε η
  tiny : 2*η*(2:ℝ)^6 ≤ 1/4
  costs : ∃ x c e : ℝ, D.controlled x c e ∧ D.affordable x c e η
  strip : |D.z.re| ≤ 2
  angles : D.region
  letters : clear D.C

def residual (hN : ∀ i, 3 ≤ N i) (m : ℕ) :=
  D.ratio hN m / D.signal ^ Fintype.card (Point N)

namespace Certified
variable {D : Scene h hu hw N} {m₀ : ℕ} (p : D.Certified m₀ K ε η)
include p

include hN in
theorem series : Tendsto D.terms atTop (𝓝 (D.ratio hN m₀)) :=
  D.ratio_limit hN p.signs p.match_time p.fine.base.field.1.scale.ne' p.order m₀ p.center
    p.fine p.strip p.angles p.letters

include hN in
theorem prices : ∀ᶠ n in atTop, ∀ B, ‖D.correction n B‖ ≤ ∏ o ∈ B, D.spent η o := by
  obtain ⟨x,c,e,hu,hp⟩ := p.costs
  exact D.estimate hN p.signs p.fine p.order hu hp p.strip p.angles p.letters

theorem priced (hz : ‖D.z‖ ≤ 2) (o : Point N) :
    D.spent η o ≤ 2*η*‖D.leading o‖ := by
  rw [spent,D.lead_signal p.fine,norm_mul]
  have he := p.fine.base.error.scale
  have hb : 1/4 ≤ ‖D.signal‖ := (p.fine.base.region.pair p.fine.arc hz).1
  nlinarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ η*‖D.base o‖ by positivity)]

include hN in
theorem stable (hz : ‖D.z‖ ≤ 2) :
    Stable adjacent D.cluster 6 (2*η) (D.residual hN m₀) := by
  refine ⟨?_,?_⟩
  · filter_upwards [p.prices hN] with n hn
    have he := p.fine.base.error.scale
    apply scale_local (D.leading_ne p.fine hz p.angles p.letters) (p.priced hz)
      (fun o => by unfold spent; positivity) hn (D.blank_correction hN p.signs n)
      (fun hd hs => D.split_correction hN p.signs n hd hs) adjacent_card (by positivity) p.tiny
  refine ((p.series hN).div_const (D.signal ^ Fintype.card (Point N))).congr ?_
  intro n
  rw [D.central_terms p.fine hz p.angles p.letters,
    mul_div_cancel_right₀ _ (pow_ne_zero _ (show D.signal ≠ 0 from p.fine.signal_ne hz))]

end Certified

end Scene

end Atlas

end Exciton
