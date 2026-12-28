module

public import Exciton.FlintElect

/-! Conditional expectations transporting test columns and mixed covariances. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

variable {r h : E → ℝ} {b : E → E} {l m : List E}

variable {k : E → ℝ} {b' : E → E}

variable {Ω Ω' Ω'' : (E →ₗ[ℝ] E) → (E →ₗ[ℝ] E) → Prop}
    {A₁ A₂ : (E → ℝ) → E → ℝ} {H' H'' : E → E →ₗ[ℝ] E} {α β γ ε δ : ℝ}
    {S T S' T' : Submodule ℝ E}

def Ineq (φ : (E → ℝ) → ℝ) (r h : E → ℝ) (K : ℝ) :=
  |φ (fun z => r z*h z)-φ r*φ h| ≤ K

theorem Mean.mixed {φ : (E → ℝ) → ℝ} (h₀ : Mean φ)
    (hr : Quiet r) (hh : Quiet h) (hk : Quiet k)
    (he : ∀ z, |k z-r z*h z| ≤ u) (hv : Ineq φ r h v) :
    |φ k-φ r*φ h| ≤ u+v := by
  have ht := hk.minus (hr.prod hh)
  have h₁ := (h₀.mono ht (Quiet.fixed u) (fun z => (abs_le.mp (he z)).2)).trans_eq (h₀.fixed _)
  have h₂ := (h₀.fixed (-u)).symm.le.trans
    (h₀.mono (Quiet.fixed _) ht (fun z => (abs_le.mp (he z)).1))
  rw [h₀.minus hk (hr.prod hh)] at h₁ h₂
  rw [← sub_add_sub_cancel (φ k) (φ (fun z => r z*h z)) (φ r * φ h)]
  exact (abs_add_le ..).trans (add_le_add (abs_le.mpr ⟨h₂,h₁⟩) hv)

theorem Recorded.quiet (hr : Recorded Ω H d z K r) : Quiet r :=
  (Classical.choose_spec hr.2).1.val

structure Moving (Ω Ω' : (E →ₗ[ℝ] E) → (E →ₗ[ℝ] E) → Prop)
    (H H' : E → E →ₗ[ℝ] E) (d ε : ℝ) (T : Submodule ℝ E)
    (A₁ : (E → ℝ) → E → ℝ) (δ : ℝ) : Prop where
  mean : ∀ x, Mean (fun r => A₁ r x)
  bounded : ∀ r, Quiet r → Quiet (A₁ r)
  record : ∀ z ∈ T, ∀ K r, Recorded Ω H d z K r → Recorded Ω' H' ε z K (A₁ r)
  back : ∀ W M, Reciprocal Ω' W M → Reciprocal Ω W M
  mixed : ∀ W M, Reciprocal Ω' W M → ∀ z ∈ T, ∀ w ∈ T, ∀ K c, 0 < K → 0 < c →
    ‖W z‖ ≤ K → ‖M w‖ ≤ c → ∀ r h u v, Recorded Ω H d z u r → Recorded Ω H d w v h →
      ∀ x, Ineq (fun r => A₁ r x) r h (δ*(K*c))

end Exciton.Glaze
