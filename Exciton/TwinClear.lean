module

public import Exciton.TwinKeep

/-! From weighted projection estimates at all prefixes to admissible block integrations. -/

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

variable {φ : (E → ℝ) → ℝ} {U V T : E → ℂ} {q q' : ℂ}
open scoped ComplexConjugate

variable {P : E → ℂ} {α β γ ε τ η κ δ : ℝ}

variable {m₀ n₀ j₀ : ℕ} {l₀ : List E}

variable {Ω : (E →ₗ[ℝ] E) → (E →ₗ[ℝ] E) → Prop}

def ClearPath (Ω : (E →ₗ[ℝ] E) → (E →ₗ[ℝ] E) → Prop) (W : E →ₗ[ℝ] E) (l : List E) :=
  ∀ u v, l = u++v → Frame u ∧ Routes Ω u (1/16) W 0

def Shining (W : E →ₗ[ℝ] E) (f : E → ℝ) (l : List E) :=
  ∀ u v, l = u++v → Lit W (sweep u f)

theorem Shining.tail (h : Shining W f (l++m)) : Shining W (sweep l f) m := by
  intro u v he
  rw [← sweep_append]
  exact h (l++u) v (by rw [he,List.append_assoc])

variable [FiniteDimensional ℝ E]

theorem Base.ready_path (hf : Base Ω f g H d) (hd : d ≤ 1/12000)
    (hp : ClearPath Ω W l) :
    Shining W f l ∧ ∀ z K h, Recorded Ω H d z K h → Follows W f h l (d*‖W z‖) := by
  have hn := hf.jet.nn
  constructor
  · intro u v he
    obtain ⟨hl,hr⟩ := hp u v he
    obtain ⟨g',H',j,hg,hb,_⟩ := hf.enter (by linarith only [hd]) hl
    refine ⟨g',H',_,j,by linarith only [hd],hg,fun x y => ?_⟩
    exact (Expense.base (hb _ _ (hr.reduce hn (by linarith only [hd])) x) hn y).trans
      (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  intro z K h hh u v he
  obtain ⟨hl,hr⟩ := hp u v he
  obtain ⟨_,_,_,_,_,hb⟩ := hf.enter (by linarith only [hd]) hl
  obtain ⟨_,b,hq,hc⟩ := hb z K h hh
  refine ⟨b,hq,fun x => ?_⟩
  have ht := Expense.at_test (hc _ _ (hr.reduce hn (by linarith only [hd])) x) hn (norm_nonneg _)
  simpa only [augment,map_zero,zero_add] using ht

end Exciton.Glaze
