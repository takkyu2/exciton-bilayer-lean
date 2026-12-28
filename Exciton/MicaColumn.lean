module

public import Exciton.MicaGraph

/-! The weighted response of any number of consecutive Gaussian directions. -/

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

variable {G : E → E} {J : E → E →ₗ[ℝ] E}

def ColumnCarries (l : List E) (H J : E → E →ₗ[ℝ] E) (b G : E → E) :=
  ∀ (W B : E →ₗ[ℝ] E) (d c : ℝ), Safe W B l d →
    (∀ x, Graph W (B+cov l) (augment H b x) 0 d c) →
    ∀ x, Graph W B (augment J G x) 0 d c

variable [FiniteDimensional ℝ E]

theorem Ready.column (h : Ready l K H) (j : Jet f g H (2*K)) (hg : Quiet g) :
    ∃ g' H', Jet (sweep l f) g' H' (2*K) ∧ Quiet g' ∧ Carries l H H' ∧
      ∀ r b, Traced r b → ∃ b', Traced (examine l f r) b' ∧ ColumnCarries l H H' b b' := by
  induction l generalizing f g H with
  | nil =>
    refine ⟨g,H,j,hg,fun W B d c z _ h => ?_,
      fun r b hr => ⟨b,hr,fun W B d c _ h => ?_⟩⟩ <;> simpa only [cov,add_zero] using h
  | cons a l ih =>
    obtain ⟨hm,h₁,h₂⟩ := h.head j
    obtain ⟨g',H',j',hg',ht,hv⟩ := ih h₁ h₂ (hm.force_quiet hg)
    refine ⟨g',H',j',hg',fun W B d c z hw hh => ht W B d c z hw.tail ?_,fun r b hr => ?_⟩
    · exact hm.graph hw.start hw.tail.self (by simpa only [cov,add_assoc] using hh)
    obtain ⟨b',hb',he⟩ := hv _ _ (hm.traced hg hr)
    refine ⟨b',hb',fun W B d c hw hh => he W B d c hw.tail ?_⟩
    exact hm.aug_graph hg hr hw.start hw.tail.self (by simpa only [cov,add_assoc] using hh)

theorem Frame.column (hl : Frame l) (j : Jet f g H D) (hd : D ≤ 1/16) (hg : Quiet g) :
    ∃ g' H', Jet (sweep l f) g' H' (4*D) ∧ Quiet g' ∧ Carries l H H' ∧
      ∀ r b, Traced r b → ∃ b', Traced (examine l f r) b' ∧ ColumnCarries l H H' b b' := by
  rw [show 4*D = 2*(2*D) by ring]
  exact (hl.ready j hd).column (j.enlarge (by linarith only [j.nn])) hg

end Exciton.Glaze
