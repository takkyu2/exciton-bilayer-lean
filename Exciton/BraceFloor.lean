module

public import Exciton.BraceCell
public import Exciton.BraceInterior
public import Exciton.ReadWindow

/-! A strictly positive per-cell error allowance, even at zeros of the independent Fourier signal. -/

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

def floorSize (d : Bool) (s r : ℕ) [NeZero s] [NeZero r] (L A η : ℝ) :=
  (1/3:ℝ) * (L⁻¹ * Real.exp (-(6*Fintype.card (Cell d s r):ℝ))) * (η/4) /
    Real.exp (4*volumeFee (1024*A/s))

theorem floor_pos (d : Bool) (s r : ℕ) [NeZero s] [NeZero r] (hL : 1 ≤ L₀)
    (hη : 0 < η) (a : ℝ) : 0 < floorSize d s r L₀ a η := by
  have hp := zero_lt_one.trans_le hL
  unfold floorSize
  positivity

theorem mean_le (hy : centeredFor hu hw d s r D.a D.F y₀) (hy₀ : 0 ≤ y₀) (hy₁ : y₀ ≤ 1) :
    |D.meanCell| ≤ Fintype.card (Cell d s r) := by
  change D.meanCell = y₀ * Fintype.card (Cell d s r) / 2 at hy
  rw [hy,abs_of_nonneg (by positivity)]
  nlinarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card (Cell d s r))]

theorem floor_le (hL : 1 ≤ L₀) (hη : 0 < η) (ha : D.a ≤ a₁)
    (hc : ∀ o, L₀⁻¹ ≤ ‖cellTrace D.driverAt o‖) (hz : D.region) (hb : clear D.C)
    (hs : ‖D.shift‖ ≤ 6) (hm : |D.meanCell| ≤ Fintype.card (Cell d s r)) (o : Point N) :
    floorSize d s r L₀ a₁ η ≤ D.initialSize η o := by
  have hp := zero_lt_one.trans_le hL
  have hn : -(6*Fintype.card (Cell d s r):ℝ) ≤ (D.shift * D.meanCell).re := by
    rw [Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.ofReal_re]
    apply le_trans _ (neg_abs_le _)
    rw [abs_mul,neg_le_neg_iff]
    exact mul_le_mul ((Complex.abs_re_le_norm _).trans hs) hm (abs_nonneg _) (by norm_num)
  have ht : (1/3:ℝ) ≤ ‖D.tagAt o‖ := hop_floor D.C (hz o) _ _ hb o
  rw [initialSize,base,norm_mul,norm_mul,Complex.norm_exp,floorSize]
  have he : volumeFee (1024*D.a/s) ≤ volumeFee (1024*a₁/s) := by
    unfold volumeFee
    gcongr
  gcongr
  exact hc o

theorem onsite_le (hh : ∀ o : Point N, heatSize h hu hw D.a D.F o ≤ L₀)
    (B : Finset (Point N)) :
    Real.exp ‖onsite (registers s r B) D.driverAt‖ ≤ Real.exp L₀ ^ B.card := by
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  apply (onsite_norm ..).trans
  rw [register_sum,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun o _ => hh o

end Scene

end Atlas

end Exciton
