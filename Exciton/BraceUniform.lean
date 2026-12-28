module

public import Exciton.BraceAllowance
public import Exciton.BraceThermal
public import Exciton.StrandSwitch

/-! One microscopic threshold for all cells, sizes, twists, and allowed Fourier variables. -/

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

variable {g v₃ C₀ X₀ : ℝ}

variable {L₀ a₁ K ε η y₀ : ℝ}

def Works (h : Wide s r) {U w : ℝ} (hu : 0 < U) (hw : 0 < w) (d : Bool)
    (a₀ a₁ T η u : ℝ) :=
  ∀ {N : Axis d → ℕ} [∀ i, NeZero (N i)] (D : Scene h hu hw N)
    {K ε y : ℝ} {m : ℕ}, D.a ∈ Set.Icc a₀ a₁ → D.F ∈ Set.Icc 0 T →
    |D.v| ≤ u → D.β*D.v^2 = D.a*U →
    centeredFor hu hw d s r D.a D.F y → 0 ≤ y → y ≤ 1 →
    Fine d s r hu hw D.a D.F K ε η → D.centered m →
    SignsAt h hu hw N D.δ → Whole D.order → D.region → clear D.C →
    phaseRoom D.ψ → |D.z.re| ≤ 2 → |D.z.im| ≤ Real.pi * spanR d s r D.a D.F →
    D.Certified m K ε η

theorem common (d : Bool) {a₀ : ℝ} (ha : 0 < a₀)
    (a₁ T : ℝ) (he : 0 < η) (ht : 2*η*(2:ℝ)^6 ≤ 1/4) :
    ∃ u : ℝ, 0 < u ∧ Works h hu hw d a₀ a₁ T η u := by
  obtain ⟨L,hL,hc⟩ := compact_cell h hu hw d ha (a₁:=a₁) (T:=T)
  let e := markAllowance h hu hw d L a₁ (a₁*U) (a₁*T) η
  have hp : 0 < e := allowance_pos ..
  refine ⟨limitHop h hu hw d a₀ a₁ e,limitHop_pos _ ha _ hp,?_⟩
  intro N inst D K ε y m h₁ h₂ hv hβ hy hy₀ hy₁ hf hm hd hl hz hb hψ hx hw'
  obtain ⟨hs,hq⟩ := D.clock_le hf.base.region.1 hx hw'
  have hh := D.mean_le hy hy₀ hy₁
  have hk := D.buy hL he h₁.2 (fun o => (hc o _ _ h₁ h₂).2) hz hb hs hh hf.base.field.1
    hq hψ (fun o => (hc o _ _ h₁ h₂).1) (a₁*U) (a₁*T)
  exact ⟨hd,hβ,hl,hm,hf,ht,⟨_,_,e,D.thermal ha hp h₁ h₂ hβ hv,hk⟩,hx,hz,hb⟩

end Scene

end Atlas

end Exciton
