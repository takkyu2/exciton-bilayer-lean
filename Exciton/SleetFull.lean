module

public import Exciton.SleetFinite

/-! The Gaussian graph estimate with no assumptions on intermediate densities or their derivatives. -/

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

variable {l m : List E}

theorem Jet.enlarge (j : Jet f g H D) (h : D ≤ K) : Jet f g H K :=
  { j with
    nn := j.nn.trans h
    bound := fun x y => (j.bound x y).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)) }

theorem Frame.ready (h : Frame l) (j : Jet f g H D) (hd : D ≤ 1/16) :
    Ready l (2*D) H := by
  have hx := j.nn
  refine ⟨by positivity,h.small (by linarith),h.safe (by positivity) (by linarith),fun x => ?_⟩
  exact Graph.beginning (fun y => j.bound x y) j.nn
    (h.safe (d:=2*D) (by positivity) (by linarith)).self

variable [FiniteDimensional ℝ E]

theorem Ready.full (h : Ready l K H) (j : Jet f g H (2*K)) (hl : Frame l) :
    Admits l (shell f) ∧ ∀ x, pool l (shell f) x = shell (sweep l f) (cap l x) := by
  induction l generalizing f g H with
  | nil => exact ⟨trivial,by simp [cap_empty,pool,sweep]⟩
  | cons a l ih =>
    obtain ⟨hk,h₁,h₂,h₃⟩ := h
    obtain ⟨ha,hc,hu⟩ := hl.cons
    have hm : Mild f g H (2*K) a := ⟨j,h₁ a List.mem_cons_self⟩
    have hs := h₂.mono hk (show K ≤ 2*K by linarith)
    have h₄ (x : E) : Graph LinearMap.id (0+cov l) (response hm x) 0 K 0 :=
      hm.graph hs.start hs.tail.self (by simpa only [cov,add_assoc] using h₃) x
    have jr := hm.output (show 0 ≤ 2*K by positivity)
      (fun x y => (h₄ x).cost hk h₂.tail.self y)
    have hr : Ready l K (response hm) :=
      ⟨hk,fun b hb => h₁ b (List.mem_cons_of_mem _ hb),h₂.tail,h₄⟩
    obtain ⟨h₅,h₆⟩ := ih hr jr hu
    have h₇ (b : E) (hb : b ∈ l) : cap [a] b = b := by
      rw [cap_one,hc _ hb,zero_smul,sub_zero]
    rw [Admits]
    refine ⟨⟨hm.integrates ha,?_⟩,fun x => ?_⟩
    · simp only [hm.complete ha]
      exact h₅.cap h₇
    rw [pool,sweep]
    simp only [hm.complete ha]
    rw [pool_cap h₇,h₆,hl.cap_step]

theorem Frame.resolve (hl : Frame l) (j : Jet f g H D) (hd : D ≤ 1/16) :
    Admits l (shell f) ∧ (∀ x, pool l (shell f) x = shell (sweep l f) (cap l x)) ∧
    ∃ g' H', Jet (sweep l f) g' H' (4*D) ∧ Carries l H H' := by
  have h := hl.ready j hd
  have hh := j.enlarge (show D ≤ 2*(2*D) by linarith only [j.nn])
  obtain ⟨h₁,h₂⟩ := h.full hh hl
  rw [show 4*D = 2*(2*D) by ring]
  exact ⟨h₁,h₂,h.run hh⟩

end Exciton.Glaze
