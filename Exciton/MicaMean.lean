module

public import Exciton.MicaFrame

/-! Real normalized integrals evaluated on bounded line-continuous functions. -/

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

structure Mean (φ : (E → ℝ) → ℝ) : Prop where
  fixed : ∀ k : ℝ, φ (fun _ => k) = k
  plus : ∀ {r h}, Quiet r → Quiet h → φ (fun t => r t+h t) = φ r+φ h
  scale : ∀ (k : ℝ) {r}, Quiet r → φ (fun t => k*r t) = k*φ r
  mono : ∀ {r h}, Quiet r → Quiet h → (∀ x, r x ≤ h x) → φ r ≤ φ h

theorem Mild.mean (j : Mild f g H D a) (x : E) :
    Mean (fun r => watch f a r x) := by
  have hp := j.post_tail x
  refine ⟨fun k => (j.posterior x).expect_const k,
    fun hr hh => expect_plus (hr.mean hp x a) (hh.mean hp x a),?_,
    fun hr hh h => (j.posterior x).mono (hr.mean hp x a) (hh.mean hp x a) (fun t => h _)⟩
  intro k r _
  simp only [watch,smul_eq_mul,mul_left_comm _ k,integral_const_mul]

variable {φ : (E → ℝ) → ℝ}

def survey (l : List E) (f : E → ℝ) (x : E) (r : E → ℝ) := examine l f r x

theorem Mean.minus (m : Mean φ) (hr : Quiet r) (hh : Quiet h) :
    φ (fun t => r t-h t) = φ r-φ h := by
  have he := m.plus (hr.minus hh) hh
  simp only [sub_add_cancel] at he
  linarith

theorem Mean.nn (m : Mean φ) (hr : Quiet r) (h : ∀ x, 0 ≤ r x) : 0 ≤ φ r :=
  (m.fixed 0).symm.le.trans (m.mono (Quiet.fixed _) hr h)

theorem Mean.affine (m : Mean φ) (hr : Quiet r) (hh : Quiet h) (d : ℝ) :
    φ (fun t => r t+d*h t) = φ r + d*φ h := by
  rw [m.plus hr ((Quiet.fixed d).prod hh),m.scale d hh]

theorem Quiet.square (hr : Quiet r) : Quiet (fun x => r x ^ 2) := by
  simp only [sq]
  exact hr.prod hr

theorem Mean.compose {τ : (E → ℝ) → E → ℝ}
    (m : Mean φ) (ho : ∀ x, Mean (fun r => τ r x)) (ht : ∀ r, Quiet r → Quiet (τ r)) :
    Mean (fun r => φ (τ r)) := by
  refine ⟨fun k => ?_,fun hr hh => ?_,fun k r hr => ?_,
    fun hr hh h => m.mono (ht _ hr) (ht _ hh) (fun x => (ho x).mono hr hh h)⟩
  · rw [show τ (fun _ => k) = fun _ => k from funext fun x => (ho x).fixed k,m.fixed]
  · exact (congrArg φ (funext fun x => (ho x).plus hr hh)).trans (m.plus (ht _ hr) (ht _ hh))
  exact (congrArg φ (funext fun x => (ho x).scale k hr)).trans (m.scale k (ht _ hr))

variable [FiniteDimensional ℝ E]

theorem Ready.survey (h : Ready l K H) (j : Jet f g H (2*K)) :
    (∀ x, Mean (Glaze.survey l f x)) ∧ ∀ r, Quiet r → Quiet (examine l f r) := by
  induction l generalizing f g H with
  | nil => exact ⟨fun _ => ⟨fun _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl,fun _ _ h => h _⟩,
      fun _ hr => hr⟩
  | cons a l ih =>
    obtain ⟨hm,h₁,h₂⟩ := h.head j
    obtain ⟨hs,hw⟩ := ih h₁ h₂
    exact ⟨fun x => (hs x).compose (τ:=watch f a) hm.mean (fun _ => hm.quiet),
      fun _ hr => hw _ (hm.quiet hr)⟩

end Exciton.Glaze
