module

public import Exciton.EchoOne

/-! Holomorphy along angle lines of the physical reading and of the reference factors. -/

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

namespace Tide
open Glide Reservoir
variable {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
variable (P : Tide h hu hw N)
variable {K ε η γ : ℝ} {θ₀ : Point N → ℂ} {ψ z₀ : ℂ}

variable {φ : Point N → ℂ}

open Knots
variable {i : Point N} {k₀ : ℕ}

variable {f : ℂ → Point N → ℂ}

theorem diff_lens (o : Point N) (κ : ℝ) : Differentiable ℂ (lens h hu hw o κ) := by
  have he : Differentiable ℂ (rotor (Fan.count (Arm d) r) κ) := by
    unfold Coupled.rotor Coupled.phase
    fun_prop
  exact differentiable_const _ |>.add ((treeEmbed h hu hw o).toContinuousLinearMap.differentiable.comp
    (he.sub (differentiable_const _)))

theorem diff_meter (κ : ℝ) (hf : ∀ o, Differentiable ℂ (f · o)) :
    Differentiable ℂ (fun z => fullMeter h hu hw κ (f z)) := by
  have he (Q : Finset (Point N)) :
      Differentiable ℂ fun z => (reports_lens h hu hw κ (f z)).collect Q := by
    induction Q using Finset.induction_on with
    | empty =>
      simp only [Reports.collect_empty]
      exact differentiable_const _
    | @insert o Q ho ih =>
      have he : (fun z => (reports_lens h hu hw κ (f z)).collect (insert o Q)) =
          fun z => lenses h hu hw κ (f z) o * (reports_lens h hu hw κ (f z)).collect Q :=
        funext fun z => (reports_lens h hu hw κ (f z)).collect_insert ho
      rw [he]
      exact ((diff_lens o κ).comp (hf o)).mul ih
  exact he univ

theorem diff_source (κ β v : ℝ) (m : ℕ) (u ψ : ℂ) (C : Point N → Option Letter)
    (hf : ∀ o, Differentiable ℂ (f · o)) :
    Differentiable ℂ fun t => readSource h hu hw ρ β v κ m (f t) C u ψ := by
  simp only [read_tag,reading]
  apply (traceLinearMap (Fock (Sites s r N)) ℂ ℂ).toContinuousLinearMap.differentiable.comp
  apply Differentiable.mul_const
  apply Differentiable.mul_const
  apply Differentiable.mul_const
  exact diff_meter κ hf

theorem diff_read (C : Point N → Option Letter) (ψ z : ℂ)
    (hf : ∀ o, Differentiable ℂ (f · o)) :
    Differentiable ℂ fun t => (P.atPoint (f t) C ψ z).exactRead P.m :=
  diff_source P.ρ P.κ₀ P.β P.v P.m (P.atPoint 0 C ψ z).fugacity ψ C hf

theorem diff_name (v κ : ℝ) (b : Option Letter) :
    Differentiable ℂ fun z => nameOf v κ z b := by
  cases b <;> simp only [nameOf,markValue,Coupled.phase] <;> fun_prop

theorem diff_symbol (C : Point N → Option Letter)
    (hf : ∀ o, Differentiable ℂ (f · o)) :
    Differentiable ℂ fun t => P.symbol (f t) C := by
  unfold symbol labelValue
  exact Differentiable.fun_finsetProd fun o _ => (diff_name _ _ _).comp (hf o)

theorem diff_cosine (hf : ∀ o, Differentiable ℂ (f · o)) :
    Differentiable ℂ fun t => P.cosineField (f t) := by
  unfold cosineField landscape cosineTerm copyAngle
  fun_prop

end Tide

end Atlas

end Exciton
