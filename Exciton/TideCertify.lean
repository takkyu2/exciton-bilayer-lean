module

public import Exciton.TideFrame

/-! All microscopic readings in the contour argument meet the local bounds. -/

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

namespace Settings
variable {P : Tide h hu hw N} (q : P.Settings K ε η γ)
include q

theorem span : 1 ≤ P.W := q.fine.base.region.1

theorem certify (hz : ∀ o, |(θ₀ o).im| ≤ 1) (hc : clear C) (hp : phaseRoom ψ)
    (hx : |z₀.re| ≤ 2) (hy : |z₀.im| ≤ Real.pi*P.W) :
    (P.atPoint θ₀ C ψ z₀).Certified P.m K ε η := by
  obtain ⟨a₀,a₁,T,u,y,hw',ha,hf,hv,he,hy₀,hy₁,hm⟩ := q.chosen
  exact hw' _ ha hf hv q.time he hy₀ hy₁ q.fine (target_charge hu hw he hm).symm q.signs
    (entire _) hz hc hp hx hy

theorem disk (hz : ∀ o, |(θ₀ o).im| ≤ 1) (hc : clear C) (hp : phaseRoom ψ)
    (hx : ‖z₀‖ ≤ 2) :
    (P.atPoint θ₀ C ψ z₀).Certified P.m K ε η := by
  refine q.certify hz hc hp ((Complex.abs_re_le_norm z₀).trans hx)
    (((Complex.abs_im_le_norm z₀).trans hx).trans ?_)
  nlinarith [q.span,Real.pi_gt_three]

include hN in
theorem band (hz : ∀ o, |(θ₀ o).im| ≤ 1) (hc : clear C) (hp : phaseRoom ψ) :
    Glide.band (P.curve hN θ₀ C ψ) (Fintype.card (Point N)) γ := by
  intro z hx
  exact (q.disk hz hc hp hx).gaussian hN hx (by linarith [q.small,q.fine.base.error.scale])

include hN in
theorem away (hz : ∀ o, |(θ₀ o).im| ≤ 1) (hc : clear C) (hp : phaseRoom ψ) :
    distant (P.curve hN θ₀ C ψ) (Fintype.card (Point N)) P.W := by
  intro z hx hy ht
  exact (q.certify hz hc hp (hx.trans (by norm_num)) ht).distant hN hx hy ht

include hN in
theorem close (hz : ∀ o, |(θ₀ o).im| ≤ 1) (hc : clear C) (hp : phaseRoom ψ)
    (o p : Point N) (hq : ∀ i, i ≠ o → i ≠ p → C i = none) :
    Close (P.curve hN θ₀ (noneAt N) ψ) (P.curve hN θ₀ C ψ)
      (Fintype.card (Point N)) γ P.W := by
  refine ⟨?_,q.away hN hz hc hp⟩
  intro z hx
  let A : Point N → Option Letter := fun i => if i=o then C i else none
  have ha : clear A := by
    intro i
    by_cases hi : i=o
    · simpa [A,hi] using hc o
    exact Or.inl (ite_eq_right hi)
  have h₀ := q.disk hz none_clear hp hx
  have h₁ := q.disk hz ha hp hx
  have h₂ := q.disk hz hc hp hx
  have hu := Scene.change_ratio (C:=A) _ hN h₀ h₁ hx o
    (fun _ hi => (ite_eq_right hi).symm)
  have hv := Scene.change_ratio (C:=C) _ hN h₁ h₂ hx p (by
    intro i hi
    by_cases hh : i=o
    · exact ite_eq_left hh
    exact (ite_eq_right hh).trans (hq i hh hi).symm)
  exact (twin_bound (h₁.live hN hx) hu hv h₁.tiny).trans
    (by linarith [q.small,q.fine.base.error.err])

end Settings

end Tide

end Atlas

end Exciton
