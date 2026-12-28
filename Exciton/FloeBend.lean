module

public import Exciton.FloeBulk

/-! A uniform centered log bound on the whole space of remaining admissible directions. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Glaze MeasureTheory Filter Topology Real
variable {A : ι → ℝ} {Λ D R α β γ ε : ℝ} {φ ψ f g : Wind N → ℝ}
    {p w : Wind N} {l₀ : List (Wind N)} {B : ℕ}

variable {I : Type} [Fintype I] {L : List (Packet N)}
    {v : I → Wind N} {b : I → ℝ}

variable [DecidableEq I] {T₀ : Type} [Fintype T₀] [Nonempty T₀] {V : I → T₀ → Wind N} {f₀ : I → T₀ → ℝ}
    {a : ι} {c : I → Point N} {d₀ : I → ℕ}

omit [DecidableEq I] in
theorem central_pool (h : Patch A univ l₀) (ha : Coeff A) (hΛ : 0 < Λ)
    (hφ : MildField φ α) (he : α ≤ 1/64) :
    ∃ d : ℝ, 0 < d ∧ ∀ (v : I → Wind N) b p,
      d * central A Λ v b (shell φ) p = pool l₀ (addFields v b (shell φ)) p := by
  obtain ⟨hm,d,hd,hh⟩ := common_shell h ha hΛ hφ he
  refine ⟨d,hd,fun v b p => ?_⟩
  rw [(hm.fields v b).2,addFields,central,mul_sum]
  exact sum_congr rfl fun i _ => by rw [hh,mul_left_comm]

theorem pool_bend {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} (hj : Jet u g H (1/16))
    {U : E → ℝ} (hd : 0 < α) (hU : ∀ x, α*U x = shell u x) (x y : E) :
    |log (U (x+y)) + log (U (x-y)) - 2*log (U x) + ‖y‖^2| ≤ ‖y‖^2/8 := by
  have he (x) : log (U x) = -totalCost u x - log α := by
    rw [(eq_div_iff hd.ne').mpr ((mul_comm ..).trans (hU x)),shell_cost,log_div (exp_pos _).ne' hd.ne',log_exp]
  simp only [he]
  have h₁ := abs_le.mp (hj.quad x y)
  have h₂ := abs_le.mp (hj.quad x (-y))
  have hn : Glaze.rate g x (-y) = -Glaze.rate g x y := by
    simp only [Glaze.rate,dot_swap _ (x+g x),map_neg]
  rw [hn,norm_neg,← sub_eq_add_neg] at h₂
  rw [abs_le]; constructor <;> linarith only [h₁,h₂]

def logCentral (A : ι → ℝ) (Λ : ℝ) (V : I → T₀ → Wind N) (f₀ : I → T₀ → ℝ)
    (φ : Wind N → ℝ) (p : Wind N) :=
  log (central A Λ (Bath.total V) (Bath.total f₀) (shell φ) p)

theorem smooth_bend (h : Waves A a c d₀ V) (f₀ : I → T₀ → ℝ) (hΛ : 0 < Λ)
    (hφ : MildField φ α) (he : α ≤ 1/64)
    (hp : Admissible A c d₀ p) (hw : Admissible A c d₀ w) :
    |logCentral A Λ V f₀ φ (p+w) + logCentral A Λ V f₀ φ (p-w) -
      2*logCentral A Λ V f₀ φ p + ‖whole A N w‖^2| ≤ ‖whole A N w‖^2/8 := by
  classical
  obtain ⟨l,u,g,H,hp',hj,hu⟩ := h.take f₀ hφ he
  obtain ⟨d,hd,hd'⟩ := central_pool (I:=I → T₀) hp' h.coef hΛ hφ he
  let U := fun x => shell u x / d
  have hx (x : Wind N) (ha : Admissible A c d₀ x) :
      logCentral A Λ V f₀ φ x = log (U (whole A N x)) := by
    unfold logCentral U
    exact congrArg log ((eq_div_iff hd.ne').mpr ((mul_comm ..).trans ((hd' _ _ _).trans (hu x ha))))
  rw [hx _ (hp.add hw),sub_eq_add_neg p w,hx _ (hp.add hw.neg),hx _ hp,map_add,map_add,map_neg,
    ← sub_eq_add_neg]
  exact pool_bend (U:=U) hj hd (fun x => mul_div_cancel₀ _ hd.ne') _ _

end Exciton.Boreas.Vortex
