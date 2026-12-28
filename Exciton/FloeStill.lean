module

public import Exciton.FloeBend

/-! Pass the branch log estimate to a bounded nonsmooth perturbation. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Glaze MeasureTheory Filter Topology Real
variable {A : ι → ℝ} {Λ D R α β γ ε : ℝ} {φ ψ f g : Wind N → ℝ}
    {p w : Wind N} {l₀ : List (Wind N)} {B : ℕ}

variable {I : Type} [Fintype I] {L : List (Packet N)}
    {v : I → Wind N} {b : I → ℝ}

variable [DecidableEq I] {T₀ : Type} [Fintype T₀] [Nonempty T₀] {V : I → T₀ → Wind N} {f₀ : I → T₀ → ℝ}
    {a : ι} {c : I → Point N} {d₀ : I → ℕ}

theorem rough_bend (h : Waves A a c d₀ V) (f₀ : I → T₀ → ℝ)
    (d : GaussianDomain A N Λ) (hΛ : 0 < Λ) (hφ : Rectangles φ (1/64)) (ht : Tame φ)
    (hp : Admissible A c d₀ p) (hw : Admissible A c d₀ w) :
    |logCentral A Λ V f₀ φ (p+w) + logCentral A Λ V f₀ φ (p-w) -
      2*logCentral A Λ V f₀ φ p + ‖whole A N w‖^2| ≤ ‖whole A N w‖^2/8 := by
  obtain ⟨M,hM⟩ := ht.2
  have hu := hφ.uniform (by norm_num) hM
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨b,hb⟩ := blur_close hu (by positivity : 0 < ε/4)
  have hm := (hφ.blur ht.1 b).mild (blur_smooth _ ht.1) (by norm_num)
  have h₁ := abs_le.mp (smooth_bend h f₀ hΛ hm le_rfl hp hw)
  have h₂ (q) :
      |logCentral A Λ V f₀ (blur b φ) q - logCentral A Λ V f₀ φ q| ≤ ε/4 :=
    d.log_bound (ht.blur b) ht hb q
  rw [abs_le]
  constructor <;> linarith only [h₁,abs_le.mp (h₂ p),abs_le.mp (h₂ (p+w)),abs_le.mp (h₂ (p-w))]

end Exciton.Boreas.Vortex
