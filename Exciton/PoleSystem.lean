module

public import Exciton.PoleTest
public import Exciton.PoleCompact

/-! Compactness for the exact scaled, charged return equation at a degenerate spectral edge. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Fermi

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {X I J E : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype E] {g : Net X E} {L : Finset X}
    {x y z : X} {U t b γ a : ℝ} {A B C P : Mat I} {K M N : Mat (Finset X)} {H : Mat (Fock X)}

variable {W D T S R Y V F : Mat I} {c r ε : ℝ}


def correction (W : Mat I) (b U : ℝ) := W + (b*U) • (1 : Mat I)
def pencil (A W : Mat I) (b U : ℝ) := A + U • correction W b U

def records (A P W S V : Mat I) : Set (Box I) :=
  {z | z.2.2.1ᴴ = z.2.2.1 ∧ z.2.2.1 * z.2.2.1 = z.2.2.1 ∧ S * z.2.2.1 = z.2.2.1 ∧
       pencil A W z.2.1 z.1 * z.2.2.1 = 0 ∧
       pencil A W z.2.1 z.1 * z.2.2.2 = z.1 • (V*z.2.2.1) ∧
       P * correction W z.2.1 z.1 * z.2.2.2 = P*V*z.2.2.1}

theorem records_closed (A P W S V : Mat I) : IsClosed (records A P W S V) := by
  unfold records pencil correction
  simp only [Set.ofPred_and]
  repeat' apply IsClosed.inter
  all_goals apply isClosed_eq <;> fun_prop

def discrepancy (V : Mat I) (a : ℝ) (z : Box I) :=
  ‖z.2.2.1 * Vᴴ * z.2.2.2 - a • z.2.2.1‖

theorem test_zero (ht : Test P W S V T a) (h : Well A P γ) (hw : W.IsHermitian) (z : Box I)
    (hz : z ∈ records A P W S V) (hu : z.1 = 0) : discrepancy V a z = 0 := by
  obtain ⟨hd,hd',hs,hj,hy,he⟩ := hz
  simp only [hu,pencil,correction,mul_zero,zero_smul,add_zero] at hj hy he
  rw [discrepancy,ht.evaluate h.cut hw ⟨hd,hd'⟩ (h.kernel hj) hs (h.kernel hy) he,sub_self,norm_zero]

theorem test_small (ht : Test P W S V T a) (h : Well A P γ) (hw : W.IsHermitian)
    (c r : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ box I c r, z ∈ records A P W S V → z.1 ≤ δ → discrepancy V a z < ε := by
  have hk := (compact_box I c r).inter_right (records_closed A P W S V)
  obtain ⟨δ,hδ,he⟩ := compact_zero hk (q:=Prod.fst) (f:=discrepancy V a)
    continuous_fst (by unfold discrepancy; fun_prop) (fun _ hz => hz.1.1.1)
    (fun z hz => test_zero ht h hw z hz.2) hε
  exact ⟨δ,hδ,fun z h₁ h₂ => he z ⟨h₁,h₂⟩⟩

end Fermi

end Exciton
