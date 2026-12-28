module

public import Exciton.MicaLayer

/-! A common real density and a family of bounded observations on the same background. -/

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

structure Base (Ω : (E →ₗ[ℝ] E) → (E →ₗ[ℝ] E) → Prop) (f : E → ℝ)
    (g : E → E) (H : E → E →ₗ[ℝ] E) (d : ℝ) : Prop where
  jet : Jet f g H d
  quiet : Quiet g
  pure : ∀ W B, Ω W B → ∀ x, Graph W B (H x) 0 d 0

def Recorded (Ω : (E →ₗ[ℝ] E) → (E →ₗ[ℝ] E) → Prop) (H : E → E →ₗ[ℝ] E)
    (d : ℝ) (z : E) (K : ℝ) (r : E → ℝ) :=
  (∀ x, |r x| ≤ K) ∧ ∃ b, Traced r b ∧ ∀ W B, Ω W B →
    ∀ x, Graph W B (augment H b x) 0 d ‖W z‖

theorem Base.estimate (h : Base Ω f g H d) : Bounds Ω f d :=
  ⟨g,H,h.jet,h.pure⟩

theorem Mild.watch_band (j : Mild f g H D a) (hr : Quiet r) (h : ∀ x, |r x| ≤ K)
    (x : E) : |watch f a r x| ≤ K := by
  simpa only [Real.norm_eq_abs] using
    j.watch_bound hr (K:=K) (by simpa only [Real.norm_eq_abs] using h) x

variable [FiniteDimensional ℝ E]

theorem Ready.band (h : Ready l K H) (j : Jet f g H (2*K)) (hr : Quiet r)
    (hb : ∀ x, |r x| ≤ c) : ∀ x, |examine l f r x| ≤ c := by
  induction l generalizing f g H r with
  | nil => exact hb
  | cons a l ih =>
    obtain ⟨hm,h₁,h₂⟩ := h.head j
    exact ih h₁ h₂ (hm.quiet hr) (hm.watch_band hr hb)

theorem Base.enter (hf : Base Ω f g H d) (hd : d ≤ 1/16) (hl : Frame l) :
    ∃ g' H', Jet (sweep l f) g' H' (4*d) ∧ Quiet g' ∧
      (∀ W B, Routes Ω l d W B → ∀ x, Graph W B (H' x) 0 d 0) ∧
      ∀ z K r, Recorded Ω H d z K r → (∀ x, |examine l f r x| ≤ K) ∧
        ∃ b', Traced (examine l f r) b' ∧ ∀ W B, Routes Ω l d W B →
          ∀ x, Graph W B (augment H' b' x) 0 d ‖W z‖ := by
  obtain ⟨g',H',j',hq,h₁,h₂⟩ := hl.column hf.jet hd hf.quiet
  refine ⟨g',H',j',hq,fun W B hw => h₁ W B d 0 0 hw.2 (hf.pure W _ hw.1),?_⟩
  rintro z K r ⟨hk,b,hr,hb⟩
  obtain ⟨b',ht,he⟩ := h₂ _ _ hr
  exact ⟨(hl.ready hf.jet hd).band (hf.jet.enlarge (by linarith only [hf.jet.nn])) hr.val hk,
    b',ht,fun W B hw => he W B d _ hw.2 (hb W _ hw.1)⟩

end Exciton.Glaze
