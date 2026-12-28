module

public import Exciton.FlintSigns

/-! A sign layer and its Gaussian block have combined covariance cost two. -/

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

open Bath Function
variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] [Nonempty T]
    {R : I → I → ℝ} {d₀ d₁ : I → ℝ} {ρ r₀ : (I → T) → ℝ} {q : (I → T) → E}
    {V : I → T → E} {k : I → T → ℝ}
    {P Q : I → E →ₗ[ℝ] E} {α β γ : ℝ}

variable {Ω Ω' Ω'' : (E →ₗ[ℝ] E) → (E →ₗ[ℝ] E) → Prop}

variable {b' : E → E} {u₀ : E → ℝ}

variable [FiniteDimensional ℝ E] {T' : Submodule ℝ E}

def selectTest (L : E →ₗ[ℝ] E) (l : List E) (f : E → ℝ) (V : I → T → E)
    (k : I → T → ℝ) (r : E → ℝ) :=
  elect L (sweep l f) (examine l f r) (Bath.total V) (Bath.total k)

theorem Passage.moving (a₀ : Passage Ω Ω' l L V P Q R α β)
    (hq : ∀ i, Routes Ω l (1/16) (Q i) 0)
    (ha : ∀ W M, Reciprocal Ω' W M → Reciprocal Ω W M) (ht : ∀ z ∈ T', L z = z)
    (hf : Base Ω f g H d) (hd : d + 64*(α*β)^2 ≤ 1/12000) (k : I → T → ℝ) :
    ∃ g' H', Base Ω' (layerF L V k (sweep l f)) g' H' (d+64*(α*β)^2) ∧
      Moving Ω Ω' H H' d (d+64*(α*β)^2) T' (selectTest L l f V k) 2 := by
  have hs : d ≤ 1/12000 := by linarith only [hd,sq_nonneg (α*β)]
  have he : d ≤ 1/16 := by linarith only [hs]
  obtain ⟨g',H',h₁,h₂⟩ := a₀.record hq hf (by linarith only [hd]) k
  obtain ⟨_,_,hj,_⟩ := hf.enter he a₀.frame
  have tr : Tray l f g H d := ⟨a₀.frame,hf.jet,he,hf.quiet⟩
  have hr := ((a₀.frame.ready hf.jet he).survey (hf.jet.enlarge (by linarith only [hf.jet.nn]))).2
  refine ⟨g',H',h₁,⟨fun x => (elect_mean L (sweep l f) (Bath.total V) (Bath.total k) x).compose
    (τ:=examine l f) tr.mean hr,fun r h => a₀.mirror.read_quiet hj (hr r h) _ _,
    fun z hz => h₂ _ (ht z hz),ha,?_⟩⟩
  intro W M hm z hz w hw K c hk hc h₃ h₄ r h u v h₅ h₆ x
  have h₇ : Safe W 0 l (1/16) := by
    simpa using (a₀.next _ _ hm.left).2.2.2.2
  rw [two_mul]
  exact (elect_mean L (sweep l f) (Bath.total V) (Bath.total k) x).mixed
    (hr _ h₅.quiet) (hr _ h₆.quiet) (hr _ (h₅.quiet.prod h₆.quiet))
    (hf.two_rates hs a₀.frame (ha _ _ hm) h₇ hk hc h₃ h₄ h₅ h₆)
    (a₀.signs hq hf hd k hm (ht _ hz) (ht _ hw) h₃ h₄ h₅ h₆ x)

end Exciton.Glaze
