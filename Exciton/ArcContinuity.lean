module

public import Exciton.ArcCompare
public import Exciton.ReadPositive

/-! Continuity of the Fock angle measurements at a real tilt and variable difference angle. -/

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

open Layout Thermal Ribbon Expansion Glide
variable {θ : Point N → ℂ} {L n₀ m₀ : ℕ}
    {C : Point N → Option Letter} {β τ₀ a W T c γ : ℝ} {D₀ b₀ z : ℂ}

theorem lens_cont (κ : ℝ) (o : Point N) :
    Continuous (lens h hu hw o κ) := by
  have he : Continuous (rotor (Fan.count (Arm d) r) κ) := continuous_reader κ (spineId s r o)
  exact continuous_const.add ((treeEmbed h hu hw o).continuous_of_finiteDimensional.comp
    (he.sub continuous_const))

theorem meter_cont (κ : ℝ) :
    Continuous (fullMeter (N:=N) h hu hw κ) := by
  have he (Q : Finset (Point N)) :
      Continuous fun θ => (reports_lens h hu hw κ θ).collect Q := by
    induction Q using Finset.induction_on with
    | empty =>
      simp only [Reports.collect_empty]
      exact continuous_const
    | @insert o Q ho ih =>
      have he : (fun θ => (reports_lens h hu hw κ θ).collect (insert o Q)) =
          fun θ => lenses h hu hw κ θ o * (reports_lens h hu hw κ θ).collect Q :=
        funext fun θ => (reports_lens h hu hw κ θ).collect_insert ho
      rw [he]
      exact ((lens_cont h hu hw κ o).comp (continuous_apply o)).mul ih
  exact he univ

theorem blank_cont (β v κ : ℝ) (m : ℕ) (u : ℝ) (ψ : ℂ) :
    Continuous fun θ : Point N → ℂ =>
      readSource h hu hw ρ β v κ m θ (noneAt N) u ψ := by
  simp only [read_tag,reading,word_blank,Matrix.mul_one]
  exact (((meter_cont h hu hw κ).mul_const _).mul_const _).matrix_trace

theorem read_phase_cont (β v κ : ℝ) (m : ℕ) (u : ℝ) (θ : Point N → ℂ) :
    Continuous fun ψ => readSource h hu hw ρ β v κ m θ (noneAt N) u ψ := by
  simp only [read_tag,tagged_eq,taggedTrace,monomial]
  fun_prop

end Atlas

end Exciton
