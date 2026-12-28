module

public import Exciton.NettingSum
public import Exciton.NettingAverage

/-! The transverse pair symbol is exactly a first angular harmonic on each leg. -/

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

open Reservoir
variable {ω b₀ b₁ δ₀ y K ε η γ v : ℝ}

open Defect
variable {L m₀ : ℕ} {θ₀ : Point N → ℂ}

def twinLetter (o u : Point N) (b c : Bool) (i : Point N) : Option Letter :=
  if i = o then some (.hop b true) else if i = u then some (.hop c false) else none

omit [∀ i, NeZero (N i)] in
theorem twin_clear (o u : Point N) (b c : Bool) : clear (twinLetter o u b c) := by
  intro i
  unfold twinLetter
  split_ifs <;> simp

omit [∀ i, NeZero (N i)] in
theorem twin_support (o u : Point N) (b c : Bool) :
    ∀ i, i ≠ o → i ≠ u → twinLetter o u b c i = none := by
  intro i hi hj
  simp [twinLetter,hi,hj]

def harmonic (o u : Point N) (θ : Point N → ℂ) :=
  Complex.exp ((θ o - θ u) * Complex.I)

theorem twin_symbol (hu : 0 < U) (hw : 0 < w) (s r : ℕ) [NeZero s] [NeZero r]
    {o u : Point N} (ho : o ≠ u) (b c : Bool) (θ : Point N → ℂ) (a F : ℝ) :
    labelValue hu hw (twinLetter o u b c) (Tide.copyAngle s r θ) a F = harmonic o u θ := by
  rw [labelValue]
  symm
  refine Eq.trans ?_ (prod_subset (subset_univ ({o,u} : Finset (Point N))) ?_)
  · rw [prod_insert (by simpa using ho : o ∉ ({u} : Finset (Point N))),prod_singleton]
    simp only [twinLetter,ite_eq_right ho.symm,nameOf,markValue,Letter.signal,
      Letter.charge,Coupled.shift,ite_true,Bool.false_eq_true,ite_false,
      Complex.ofReal_one,mul_one,Coupled.phase,Tide.copyAngle,registerHome,
      Int.cast_one,Int.cast_neg,one_mul,neg_mul,harmonic,← Complex.exp_add,add_mul,sub_eq_add_neg]
  intro i _ hi
  rw [twin_support _ _ _ _ _ (fun hi' => hi (by simp [hi'])) (fun hi' => hi (by simp [hi'])),nameOf]

omit [∀ i, NeZero (N i)] in
theorem harmonic_norm (o u : Point N) (hr : ∀ i, (θ₀ i).im = 0) :
    ‖harmonic o u θ₀‖ = 1 := by simp [harmonic,Complex.norm_exp,hr]

end Atlas

end Exciton
