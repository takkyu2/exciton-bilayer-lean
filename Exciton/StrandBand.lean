module

public import Exciton.StrandStable

/-! Gaussian control on the central disk and decay in both Fourier tails. -/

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

namespace Certified
variable {D : Scene h hu hw N} {m₀ : ℕ} (p : D.Certified m₀ K ε η)
include p

include hN in
theorem restore (hz : ‖D.z‖ ≤ 2) :
    D.ratio hN m₀ = D.residual hN m₀ * D.signal ^ Fintype.card (Point N) := by
  rw [residual,div_mul_cancel₀ _ (pow_ne_zero _ (show D.signal ≠ 0 from p.fine.signal_ne hz))]

include hN in
theorem live (hz : ‖D.z‖ ≤ 2) : D.ratio hN m₀ ≠ 0 := by
  rw [p.restore hN hz]
  exact mul_ne_zero (p.stable hN hz).live (pow_ne_zero _ (show D.signal ≠ 0 from p.fine.signal_ne hz))

include hN in
theorem gaussian {γ : ℝ} (hz : ‖D.z‖ ≤ 2) (hd : 6*ε+256*η ≤ γ) :
    let M := Fintype.card (Point N)
    Real.exp (-(γ*M)) ≤ ‖D.ratio hN m₀ / Glide.gauss M D.z‖ ∧
      ‖D.ratio hN m₀ / Glide.gauss M D.z‖ ≤ Real.exp (γ*M) := by
  have hb := (p.stable hN hz).bounds
  have he : ‖D.signal / Complex.exp (D.z^2/4) - 1‖ ≤ 3*ε :=
    p.fine.base.region.relative hz
  have hη := p.fine.base.error.scale
  have hε := p.fine.base.error.err
  rw [p.restore hN hz]
  exact Glide.compare_gauss (by positivity) (by linarith [p.fine.arc])
    (by positivity) (by linarith [p.tiny]) he hb.1 hb.2 (by linarith)

include hN in
theorem vertical :
    ‖D.ratio hN m₀‖ ≤ (η/2 + ‖D.signal‖)^Fintype.card (Point N) := by
  have hn : (∏ o, ‖D.base o‖) > 0 :=
    prod_pos fun o _ => norm_pos_iff.mpr (D.base_ne p.fine.base.time p.angles p.letters o)
  apply le_of_tendsto (p.series hN).norm
  filter_upwards [p.prices hN] with n hW
  have ht := polynomial_per_site hW (b:=D.leading) (d:=fun o => ‖D.base o‖)
    (r:=‖D.signal‖) (s:=η/2) (fun o => by rw [D.lead_signal p.fine,norm_mul])
    (fun _ => le_rfl)
  rw [terms,norm_div,norm_prod,div_le_iff₀ hn,mul_comm]
  exact ht

include hN in
theorem distant (hx : |D.z.re| ≤ 1/4) (hy : 1 ≤ |D.z.im|)
    (ht : |D.z.im| ≤ Real.pi*spanR d s r D.a D.F) :
    ‖D.ratio hN m₀‖ ≤ Real.exp (-(Fintype.card (Point N):ℝ)/10) := by
  have he : ‖D.signal‖ ≤ Real.exp (-(1/6:ℝ)) := p.fine.base.region.2.2 D.z hx hy ht
  apply (p.vertical hN).trans
  rw [show -(Fintype.card (Point N):ℝ)/10 = Fintype.card (Point N)*(-(1/10:ℝ)) by ring,
    Real.exp_nat_mul]
  have hp := p.fine.base.error.scale
  apply pow_le_pow_left₀ (by positivity)
  have hl : Real.exp (-(1/6:ℝ)) ≤ 6/7 := by
    rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp (1/6)]
  linarith [p.tiny,Real.add_one_le_exp (-(1/10))]

end Certified

end Scene

end Atlas

end Exciton
