module

public import Exciton.ReadWindow
public import Exciton.ReadExpense

/-! A cell error chosen before the fan length, repulsion, imbalance and box. -/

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


open Clockwork
variable {n' m' : ℕ} {l₀ : List (Event N)} {θ : BlockId s r N → ℂ}

variable (D : ∀ i : BlockId s r N, Mat (Register i)) (κ : ℝ) (B : Point N → Option Letter)
  (t₀ : ℂ) (θ : BlockId s r N → ℂ) (l₀ : List (Event N)) (S : Finset (Beats (Event N) n'))
variable {v₂ g ε : ℝ}
open Census
open Filter Topology
variable {a : ℝ}
open Knots
variable {A L : Finset (Point N)} {η : ℝ}
open Reservoir
variable {t₁ C₁ : ℝ}
variable {ω b₀ b₁ δ y : ℝ}
variable {z : ℂ} {K : ℝ}
variable {γ : ℝ}

omit [NeZero s] in
theorem tighten (ht : Tight s a C₁ ε η) (h₀ : 0 < γ) (h₁ : γ ≤ ε) :
    Tight s a C₁ γ η := by
  have hu : arcFloor C₁ ε ≤ arcFloor C₁ γ := by unfold arcFloor; linarith
  have he := ht.scale
  refine ⟨h₀.le,ht.safe.trans_le hu,ht.scale,ht.tiny,?_⟩
  refine le_trans ?_ (ht.fits.trans ?_)
  · unfold delayConstant
    gcongr
  gcongr

theorem tolerance (s : ℕ) [NeZero s] (b₁ K : ℝ) (hγ : 0 < γ) (hg : γ ≤ 1/1000000) :
    ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧ ε ≤ 1/24 ∧ 6*ε+576*η ≤ γ ∧
      ∀ a ≤ b₁, Tight s a 2 ε η ∧ 48*expense s a K ε ≤ η := by
  let η := γ/1152
  have hp : 0 < η := by unfold η; positivity
  obtain ⟨e,he,ht⟩ := tight_possible s b₁ 2 hp (by unfold η; linarith)
  let P := 48 * expense s b₁ K 1
  have hP : 0 < P := by unfold P expense delayConstant; positivity
  let ε := min (min e (γ/12)) (η/P)
  have h₀ : 0 < ε := by unfold ε; positivity
  have h₁ : ε ≤ e := (min_le_left ..).trans (min_le_left ..)
  have h₂ : ε ≤ γ/12 := (min_le_left ..).trans (min_le_right ..)
  have h₃ : ε*P ≤ η := (le_div_iff₀ hP).mp (min_le_right ..)
  refine ⟨ε,η,h₀,hp,by linarith,by unfold η; linarith,fun a ha =>
    ⟨tighten (ht a ha) h₀ h₁,?_⟩⟩
  have hh : expense s a K ε ≤ expense s b₁ K ε := by
    unfold expense delayConstant volumeFee
    gcongr
  have hx : ε*P = 48*expense s b₁ K ε := by unfold P expense delayConstant; ring
  linarith

def widthCost (s : ℕ) (b₁ ω : ℝ) :=
  Real.sqrt (1*Reservoir.ratio ((2*s:ℝ)^3) b₁ (b₁*Reservoir.hot ω))

theorem span_bound (h : Wide s r) (d : Bool) (hω : 0 < ω) (ho : ω ≤ 1/2)
    (hs' : 1352 * Reservoir.hot ω ≤ s) (hb : 1 ≤ a) (ha : a ≤ b₁)
    (hF : 0 < F) (hh : F ≤ Reservoir.hot ω) :
    Fan.count (Arm d) r / spanR d s r a F ≤ widthCost s b₁ ω := by
  have hs : 32 ≤ ω*s := by
    unfold Reservoir.hot at hs'
    rw [← mul_div_assoc,div_le_iff₀ hω] at hs'
    linarith
  have hc := (geometry h hω ho hs d).realize beginAt endAt hb ha 1
  have hx : |a*F| ≤ b₁ * Reservoir.hot ω := by
    rw [abs_of_pos (mul_pos hc.b_pos hF)]
    exact mul_le_mul ha hh hF.le hc.B_pos.le
  exact hc.core_ratio hx

end Atlas

end Exciton
