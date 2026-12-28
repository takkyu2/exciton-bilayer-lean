module

public import Exciton.MicaPrice

/-! Projection, averaging, and payment for both covariance terms of an affine response. -/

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

variable [FiniteDimensional ℝ E]

theorem Layer.aug_graph (h : Layer P Q L V H R α β) (j : Jet f g H D) (hr : Traced r b)
    (hq : ∀ i x, ‖Q i (b x)‖ ≤ ‖Q i (L z)‖) (ho : Cover Q L W R β) (k : I → T → ℝ)
    (hd : 0 ≤ d) (hb : Fits W B (d + 64*(α*β)^2)) (hc : ∀ y, ‖W (L y)‖ ≤ ‖W y‖)
    (hg : ∀ x, Graph W (L.comp (B.comp L)) (augment H b x) 0 d ‖W z‖) (x : E) :
    Graph W B (augment (layerH L V k f g H)
      (elected L f g r b (Bath.total V) (Bath.total k)) x) 0 (d + 64*(α*β)^2) ‖W z‖ := by
  let U := shiftedU L f (Bath.total V) (Bath.total k)
  let G := slopes L g (Bath.total V)
  let J := jets L H (Bath.total V)
  let M := moveGrad L b (Bath.total V)
  have h₀ : Graph W B (augment (averageH U J) (sway U M) x) 0 d ‖W z‖ := by
    intro y
    simp only [augment,avgH_apply,sway,bias,← sum_add_distrib,← smul_add]
    have h₁ (i : I → T) : Graph W B (fun u => J i x u + M i x) 0 d ‖W z‖ := by
      have ht := (hg (L x+Bath.total V i))
      rw [← map_zero L] at ht
      simpa only [J,M,jets,shiftH,moveGrad,augment,map_add,LinearMap.comp_apply] using
        ht.scale hc hc
    exact Graph.mix (hb.reduce hd (by linarith [sq_nonneg (α*β)]))
      (fun i _ => (freq_pos U x i).le) (freq_sum U x)
      (G:=fun i u => J i x u + M i x) (fun i _ => h₁ i) y
  rw [show (64:ℝ)*(α*β)^2 = 4*(2*(8*(α*β)^2)) by ring] at hb ⊢
  refine h₀.spend hd (by positivity) hb (Expense.iff.mpr fun y => ?_)
  change ‖W ((averageH U J x y - penalty (freq U x) (fun i => G i x) y +
    (sway U M x - Glaze.levy (freq U x) (fun σ => r (L x + Bath.total V σ)) (fun i => G i x))) -
    (averageH U J x y + sway U M x))‖^2 ≤ _
  rw [show ∀ a b c d : E, a-b+(c-d)-(a+c) = -b-d by intros; abel]
  exact mixed_penalty ((h.price j ho k x).base (by positivity) y)
    ((h.levy j hr hq ho k x).trans (mul_le_mul_of_nonneg_right
      (by linarith only [sq_nonneg (α*β)]) (norm_nonneg _)))

end Exciton.Glaze
