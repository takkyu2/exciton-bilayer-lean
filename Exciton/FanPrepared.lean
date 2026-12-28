module

public import Exciton.FanCoefficients

/-! A single finite tree size and a common positive interaction interval for all local estimates. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Grove

open Fermi Cold Weak Magnet Virtual
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {A : Type} [Fintype A] [DecidableEq A]
    {t U a b : ℝ} {s r : ℕ} [NeZero s] [NeZero r]

namespace Fan
variable (D : Fan A) {i j : A} {k : Fin (len s r)} {l : Fin (2*r)}

open Coupled Filter Topology
variable {b₀ b₁ H₀ H₁ F ε : ℝ} {ht : 0 < t} {hu : 0 < U}

variable {ι : Type} [DecidableEq ι] [Fintype ι] {x y : ι} (h : x ≠ y)

def Prepared (s r : ℕ) [NeZero s] [NeZero r] (ht : 0 < t) (hu : 0 < U)
    (b₀ b₁ H₀ H₁ ε : ℝ) :=
  D.SingleCost s r t U ∧ D.Exchange s r ht hu ∧ D.Ports s r ht hu ∧
  ∀ b F, Coupled.Range s b₀ b₁ H₀ H₁ b F →
    D.Field s r ht hu b F ε ∧ D.Coefficients s r ht hu b F

set_option synthInstance.maxSize 512 in
include h in
theorem choose_tree (ht : 0 < t) (hs : 8 ≤ s) (hd : Fintype.card ι ≤ 3)
    (hb : 0 < b₀) (b₁ H₀ H₁ : ℝ) (he : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ [NeZero r], ∃ δ : ℝ, 0 < δ ∧
    ∀ U : ℝ, ∀ hu : 0 < U, U ≤ δ → (axes h).Prepared s r ht hu b₀ b₁ H₀ H₁ ε := by
  have hp : (0:ℝ) < s := by exact_mod_cast NeZero.pos s
  have hk := accurate (show 0 < b₀*(s:ℝ)/1352 by positivity) (32*b₁*s) (H₀/(64*s)) he
  let : Nonempty ι := ⟨x⟩
  filter_upwards [(count_increases (A:=ι × Bool)).eventually hk] with r hr instR
  obtain ⟨δ,hδ,hh⟩ := resolved (r:=r) h ht hs hd
  refine ⟨δ,hδ,fun U hu hU => ?_⟩
  obtain ⟨ha,hc,hl⟩ := hh U hu hU
  exact ⟨ha,hc,hl,fun b F hw => ⟨(axes h).field hc hw he hr,
    (axes h).coefficients hc hl hw⟩⟩

end Fan

end Grove

end Exciton
