module

public import Exciton.ReadHermitian

/-! The observation-free sample has an ordinary positive-definite heat kernel at every real twist. -/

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

def noneAt (N : Axis d → ℕ) : Point N → Option Letter := fun _ => none

omit [∀ (i : Axis d), NeZero (N i)] in
theorem none_clear : clear (noneAt N) := fun _ => Or.inl rfl

theorem none_label (a F : ℝ) : labelValue hu hw (noneAt N) θ a F = 1 := by
  simp [labelValue,noneAt,nameOf]

theorem blank_spin (a F : ℝ) : spinWords h hu hw ρ (noneAt N) a F =
    exp (blockGas (N:=N) h hu hw ρ a ((motif d).transverse s r hw hu a F) (a*F:ℝ)) := by
  have hh (κ : ℝ) : observe s r κ (noneAt N) = fun i => (1 : Mat (Register i)) := by
    funext i
    cases i <;> simp [observe,noneAt,silent]
  rw [spinWords,hh,tensor_one,one_mul]

omit [NeZero s] [NeZero r] [∀ (i : Axis d), NeZero (N i)] in
theorem real_reader (κ : ℝ) (i : BlockId s r N) (z : ℂ) (hz : z.im = 0) :
    (reader κ i z).IsHermitian := by
  cases i
  · simp only [reader,IsHermitian,rotor_adj,Complex.conj_eq_iff_im.mpr hz]
  exact isHermitian_one

omit [NeZero s] [NeZero r] [∀ (i : Axis d), NeZero (N i)] in
theorem continuous_reader (κ : ℝ) (i : BlockId s r N) : Continuous (reader κ i) := by
  cases i with
  | inr x => exact continuous_const
  | inl x =>
    change Continuous (rotor (Fan.count (Arm d) r) κ)
    unfold Coupled.rotor Coupled.phase
    fun_prop

include hN in
theorem positive_kernel (he : ∀ i, Even (side s r i * N i))
    (hC : Calibrated d s r hu hw a F C₁ ε η) :
    (spinWords h hu hw ρ (noneAt N) a F).PosDef := by
  rw [blank_spin]
  exact exp_positive (block_self h hu hw hN ρ _ he a F hC.field.1.scale.ne')

end Atlas

end Exciton
