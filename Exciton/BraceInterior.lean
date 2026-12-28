module

public import Exciton.BraceLens
public import Exciton.ArcRoom

/-! Uniform norms on the Fourier rectangle for the source and actual tree reports. -/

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

def innerPrice (h : Wide s r) {U w : ℝ} (hu : 0 < U) (hw : 0 < w) (d : Bool) :=
  let k := maxIsland (plan h hu hw d).piece
  let n := Fan.count (Arm d) r
  Real.exp (Fintype.card (Plot d s r) * (2*22*(k:ℝ))) * (2+rotorPrice n) * (4 * ((k:ℝ)+1))

theorem clock_le (hs : 1 ≤ spanR d s r D.a D.F)
    (hx : |D.z.re| ≤ 2) (hy : |D.z.im| ≤ Real.pi*spanR d s r D.a D.F) :
    ‖D.shift‖ ≤ 6 ∧ ‖D.clock‖ ≤ 6 := by
  have h₁ : ‖D.shift‖ ≤ 6 := by
    have hp := zero_lt_one.trans_le hs
    rw [shift,readShift,norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le,div_le_iff₀ hp]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    nlinarith [Real.pi_lt_four]
  exact ⟨h₁,by rw [clock,readTime,norm_mul,Complex.norm_I,mul_one,norm_neg]; exact h₁⟩

theorem twists (ht : ‖D.clock‖ ≤ 6) (hp : phaseRoom D.ψ) :
    ‖firstBias D.clock D.ψ‖ + ‖secondBias D.clock D.ψ‖ ≤ 22 := by
  unfold firstBias secondBias
  refine (add_le_add (norm_add_le ..) (norm_sub_le ..)).trans ?_
  rw [norm_div,norm_mul,norm_mul,Complex.norm_I,Complex.norm_ofNat]
  linarith [hp.2,Real.pi_lt_four]

theorem tilted_le (ht : ‖D.clock‖ ≤ 6) (hp : phaseRoom D.ψ) (Q : Finset (Point N)) :
    ‖exp ((building h hu hw N).subSource (fullCells s r Q)
        (firstBias D.clock D.ψ) (secondBias D.clock D.ψ))‖ ≤
      Real.exp (Fintype.card (Plot d s r) * (2*22*(maxIsland (plan h hu hw d).piece:ℝ)))^Q.card := by
  let P := plan h hu hw d
  apply (Virtual.exp_norm _).trans
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  refine ((building h hu hw N).sub_norm (repeat_size P.piece Prod.fst (Tile.copies P N))
    (D.twists ht hp) _).trans_eq ?_
  rw [full_size,Nat.cast_mul]
  ring

theorem inner_le (hv : Zone (Fan.count (Arm d) r) D.center g D.width)
    (ht : ‖D.clock‖ ≤ 6) (hp : phaseRoom D.ψ) (hz : D.region) (Q : Finset (Point N)) :
    ‖D.interior Q‖ ≤ innerPrice h hu hw d ^ Q.card := by
  have hl := collect_le h hu hw (reports_lens h hu hw D.width (D.θ ∘ spineId s r))
    (fun o => lens_le h hu hw o hv (hz o)) Q
  have hb := collect_le h hu hw (reports_letters h hu hw D.width D.C)
    (fun o => physical_le h hu hw o hv (D.C o)) Q
  rw [interior,innerRead,innerPrice]
  rw [mul_pow,mul_pow]
  have hn := rotor_nn (Fan.count (Arm d) r)
  exact (norm_mul_le ..).trans (mul_le_mul ((norm_mul_le ..).trans
    (mul_le_mul (D.tilted_le ht hp Q) hl (norm_nonneg _) (by positivity)))
      hb (norm_nonneg _) (by positivity))

end Scene

end Atlas

end Exciton
