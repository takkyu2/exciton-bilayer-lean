module

public import Exciton.ReadPacket

/-! Absolute bound on the full vertical period, including phases where the independent transform could vanish. -/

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

namespace Fine
variable {hu : 0 < U} {hw : 0 < w}
variable (hC : Fine d s r hu hw a F K ε η)
include hC

include hN in
theorem vertical (hx : |z.re| ≤ 2) (hθ : ∀ o, |(θ (spineId s r o)).im| ≤ 1) (hB : clear B) :
    ‖packetValue h hu hw ρ B θ a F z‖ ≤
      (η/4 + ‖siteSignal hu hw d s r a F z‖)^Fintype.card (Point N) := by
  let l := (univ : Finset (Event N)).toList
  have hl : Whole l := entire _
  have hp := hC.base.error.scale
  have hb : ‖bankOnly d s r a F z‖ ≤ 4 := hC.base.region.bank hC.arc hx
  have hn : (∏ o, ‖idealAt h hu hw B θ a F z o‖) > 0 :=
    prod_pos fun o _ => norm_pos_iff.mpr (hC.ideal_ne h B θ z hθ hB o)
  apply le_of_tendsto (hC.clock_limit h hN ρ B θ l z hl hθ hB).norm
  filter_upwards [hC.all_costs h hN ρ B θ l z hl hθ] with n hW
  have ht := polynomial_per_site hW
    (b:=prior h hu hw B θ a F z) (d:=fun o => ‖idealAt h hu hw B θ a F z o‖)
    (r:=‖treeOnly hu hw d s r a F z‖) (s:=η/16)
    (fun o => by rw [hC.prior_eq h B θ z o,norm_mul]) (hC.per_cell h B θ hx hθ hB)
  rw [clockValue,norm_mul,norm_div,norm_prod,norm_pow,signal_product,norm_mul]
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ht hn.le) (by positivity)).trans ?_
  rw [mul_div_cancel_left₀ _ hn.ne',← mul_pow,add_mul]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) _

include hN in
theorem far (hx : |z.re| ≤ 1/4) (hy : 1 ≤ |z.im|) (ht : |z.im| ≤ Real.pi*spanR d s r a F)
    (hθ : ∀ o, |(θ (spineId s r o)).im| ≤ 1) (hB : clear B) :
    ‖packetValue h hu hw ρ B θ a F z‖ ≤
      Real.exp (-(Fintype.card (Point N):ℝ)/10) := by
  have he : ‖siteSignal hu hw d s r a F z‖ ≤ Real.exp (-(1/6:ℝ)) :=
    hC.base.region.2.2 z hx hy ht
  apply (hC.vertical h hN ρ B θ (hx.trans (by norm_num)) hθ hB).trans
  rw [show -(Fintype.card (Point N):ℝ)/10 = Fintype.card (Point N)*(-(1/10:ℝ)) by ring,
    Real.exp_nat_mul]
  have hp := hC.base.error.scale
  apply pow_le_pow_left₀ (by positivity)
  have hl : Real.exp (-(1/6:ℝ)) ≤ 6/7 := by
    rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp (1/6)]
  linarith [hC.base.error.tiny,Real.add_one_le_exp (-(1/10))]

end Fine

end Atlas

end Exciton
