module

public import Exciton.FlintSign

/-! Averaging a scalar product under a sign layer and transporting prior errors. -/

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

variable {J : Type} [Fintype J] [Nonempty J] {v₀ : J → E} {k₀ : J → ℝ}

theorem Mirror.read_quiet [FiniteDimensional ℝ E] (hl : Mirror L)
    (j : Jet f g H D) (hr : Quiet r) (v₀ : J → E) (k₀ : J → ℝ) :
    Quiet (Glaze.elect L f r v₀ k₀) := by
  have he : ∀ i, Quiet (moveTest L r v₀ i) := by
    intro i
    obtain ⟨M,hm,hb⟩ := hr.limit
    refine ⟨fun x y => ?_,M,hm,fun _ => hb _⟩
    simp only [moveTest,map_add,map_smul,add_right_comm (L x) _ (v₀ i)]
    exact hr.cont (L x+v₀ i) (L y)
  exact Quiet.fold (F:=fun i x => freq (shiftedU L f v₀ k₀) x i * moveTest L r v₀ i x)
    (fun i => (freq_quiet (J:=jets L H v₀) (G:=slopes L g v₀)
      (fun j₀ => hl.shift j (v₀ j₀) (k₀ j₀)) i).prod (he i))

theorem elect_mean (L : E →ₗ[ℝ] E) (f : E → ℝ) (v₀ : J → E) (k₀ : J → ℝ) (x : E) :
    Mean (fun r => elect L f r v₀ k₀ x) := by
  unfold elect ballot moveTest
  refine ⟨fun c => ?_,fun _ _ => ?_,fun c {_} _ => ?_,fun _ _ h => ?_⟩
  · rw [← sum_mul,freq_sum,one_mul]
  · simp only [mul_add,sum_add_distrib]
  · simp only [mul_left_comm _ c,← mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (freq_pos ..).le

end Exciton.Glaze
