module

public import Exciton.ReadCosine

/-! The strengths and the clock scale are uniform in the torus, temperature range and twists. -/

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

theorem per_face {a F : ℝ} (hf : (motif d).Coefficients s r hw hu a F) (q : Reach d) :
    let κ := (motif d).transverse s r hw hu a F
    a/(1024*s) ≤ strengthAt h hu hw a κ q ∧ strengthAt h hu hw a κ q ≤ 1024*a/s :=
  J_bounds h hu hw hf q.property

theorem note_norm {γ : ℝ} (hg : 0 ≤ γ) {z : ℂ} (hz : ‖z‖ = 1) (k : Note) :
    ‖tone γ z k‖ ≤ γ := by
  rcases k with _|(_|_) <;>
    simp [tone,norm_pow,norm_inv,hz,abs_of_nonneg hg] <;> linarith

omit [∀ (i : Axis d), NeZero (N i)] in
theorem fee_bound {a F : ℝ} (hf : (motif d).Coefficients s r hw hu a F) (ha : 0 ≤ a)
    (e : Event N) :
    ‖fee h hu hw ρ ((motif d).transverse s r hw hu a F) a e‖ ≤ 1024*a/s := by
  obtain ⟨hl,hr⟩ := per_face h hu hw hf e.2.1
  refine le_trans (note_norm (le_trans (by positivity) hl) ?_ e.2.2) hr
  simp [phaseStep,Virtual.phase,Complex.norm_exp]

theorem late_fee (L : ℝ) : ∀ᶠ n in atTop, 0 < n ∧ durationFee L n ≤ 1/2 := by
  have hh : Tendsto (durationFee L) atTop (𝓝 0) := by
    have ht : Tendsto dt atTop (𝓝 0) := tendsto_nhdsWithin_iff.mp dt_pos |>.1
    change Tendsto (fun n => dt n * L * 6144^2) atTop (𝓝 0)
    simpa using (ht.mul_const L).mul_const (6144^2:ℝ)
  exact (eventually_gt_atTop 0).and
    ((hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).mono fun _ h => le_of_lt h)

end Atlas

end Exciton
