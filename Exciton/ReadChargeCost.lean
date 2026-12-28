module

public import Exciton.ReadDisk
public import Exciton.ReadStable

/-! The price of taking a complex Fourier angle is bounded by the ratio of spin width to reservoir width. -/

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

def expense (s : ℕ) (a K ε : ℝ) :=
  6144 * delayConstant ε * Real.exp (4 * volumeFee (1024*a/s)) * Real.exp (4*K)

structure Fine (d : Bool) (s r : ℕ) [NeZero s] [NeZero r] {U w : ℝ}
    (hu : 0 < U) (hw : 0 < w) (a F K ε η : ℝ) : Prop where
  base : Calibrated d s r hu hw a F 2 ε η
  arc : ε ≤ 1/24
  balance : Fan.count (Arm d) r / spanR d s r a F ≤ K
  slip : 48 * expense s a K ε ≤ η

namespace Fine
variable {hu : 0 < U} {hw : 0 < w}
variable (hC : Fine d s r hu hw a F K ε η)
include hC

theorem span_pos : 0 < spanR d s r a F := zero_lt_one.trans_le hC.base.region.1

theorem span_bound (hx : |z.re| ≤ 2) :
    (Fan.count (Arm d) r:ℝ) * |(readShift d s r a F z).re| ≤ 2*K := by
  have hp := hC.span_pos
  rw [readShift,Complex.div_ofReal_re,abs_div,abs_of_pos hp,← mul_div_assoc,
    mul_comm (Fan.count (Arm d) r:ℝ),mul_div_assoc]
  exact mul_le_mul hx hC.balance (by positivity) (by norm_num)

omit [∀ (i : Axis d), NeZero (N i)] in
theorem tag (hx : |z.re| ≤ 2) (o : Point N) :
    ‖numberTag loadAt (readTime d s r a F z) (spineId s r o)‖ ≤ Real.exp (2*K) := by
  apply (tag_bound loadAt (readTime d s r a F z) (spineId s r o) (n:=(Fan.count (Arm d) r:ℝ)) (fun p => spin_charge _ p)).trans
  rw [Real.exp_le_exp,readTime]
  simpa [Complex.mul_im] using hC.span_bound hx

theorem mean_control (hx : |z.re| ≤ 2) :
    ‖Complex.exp (-(readShift d s r a F z * baselineMean hu hw d s r a F))‖ ≤
      Real.exp (2*K) := by
  rw [Complex.norm_exp,Real.exp_le_exp,Complex.neg_re,Complex.mul_re,Complex.ofReal_im,
    mul_zero,sub_zero,Complex.ofReal_re]
  have hm : |baselineMean hu hw d s r a F| ≤ Fan.count (Arm d) r :=
    Data.mean_bound _ _ (tower_bound (Fan.count (Arm d) r) (strength a U ((motif d).coreRate s r hw hu)))
  apply (neg_le_abs _).trans
  rw [abs_mul,mul_comm]
  exact (mul_le_mul_of_nonneg_right hm (abs_nonneg _)).trans (hC.span_bound hx)

omit [∀ (i : Axis d), NeZero (N i)] in
theorem bare_loss (h : Wide s r) (hx : |z.re| ≤ 2) (o : Point N) :
    ‖(exp (drivenHeat h hu hw a F (spineId s r o))).trace‖ *
        ‖numberTag loadAt (readTime d s r a F z) (spineId s r o)‖ ≤
      ‖baseAmp h hu hw a F z o‖ * Real.exp (4*K) := by
  have he := mul_le_mul (hC.mean_control hx) (hC.tag hx o) (norm_nonneg _) (Real.exp_pos _).le
  rw [Complex.exp_neg,norm_inv,← Real.exp_add,show 2*K+2*K=4*K by ring] at he
  rw [baseAmp,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((inv_mul_le_iff₀ (norm_pos_iff.mpr (Complex.exp_ne_zero _))).mp he) (norm_nonneg _)

end Fine

end Atlas

end Exciton
