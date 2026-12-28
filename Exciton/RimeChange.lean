module

public import Exciton.RimeMean
public import Exciton.RimeField

/-! Realize the largest oscillation in each coordinate by one actual Hessian test. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

open Bath Function
variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] [Nonempty T]
    {R : I → I → ℝ} {b b' : I → ℝ} {ρ : (I → T) → ℝ} {q : (I → T) → E}
    {U : (I → T) → E → ℝ} {G : (I → T) → E → E}

variable {V : I → T → E} {k : I → T → ℝ}


def MeasureBound (W L : E →ₗ[ℝ] E) (b : I → ℝ) (V : I → T → E)
    (H : E → E →ₗ[ℝ] E) (u : ℝ) :=
  ∀ y (a c : I → T) (z : I → E),
    Bath.energy b (fun i => dot (L y) ((V i (a i)-V i (c i)) +
      H (z i) (V i (a i)-V i (c i)))) ≤ (u * ‖W y‖)^2

theorem Jet.sensitive [FiniteDimensional ℝ E] (h : Jet f g H D) (hl : Mirror L)
    (hv : MeasureBound W L b V H u) (x : E) :
    Sensitive W b (fun σ => slopes L g (Bath.total V) σ x) u := by
  intro y
  let F := reading (fun σ => slopes L g (Bath.total V) σ x) y
  have he (i : I) : ∃ (a c : T) (z : E), osc F i =
      |dot (L y) ((V i a - V i c) + H z (V i a - V i c))| := by
    obtain ⟨σ,a,hσ⟩ := osc_max F i
    obtain ⟨z,hz⟩ := h.shift_diff hl x y (Bath.total V σ) (V i a-V i (σ i))
    refine ⟨a,σ i,z,?_⟩
    rw [hσ,abs_sub_comm]
    simp only [F,reading,slopes,Bath.total_change,hz]
  choose a c z he using he
  have hh := hv y a c z
  change Bath.energy b (osc F) ≤ _
  simpa only [Bath.energy,he,mul_pow,sq_abs] using hh


end Exciton.Glaze
