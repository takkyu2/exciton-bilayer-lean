module

public import Exciton.GaleDeficit
public import Exciton.FloeBend

/-! Use the same pinned Jacobian for a weight and for its bounded positive insertions. -/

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

theorem admits_below (h : Admits l₀ f) (hg : Measurable g) (hn : ∀ x, 0 ≤ g x)
    (he : ∀ x, g x ≤ f x) : Admits l₀ g := by
  induction l₀ generalizing f g with
  | nil => trivial
  | cons a l ih =>
    rw [Admits] at h ⊢
    have hi (x : Wind N) : Integrable (fun t : ℝ => g (x+t • a)) := by
      refine (h.1 x).mono' (hg.comp (show Continuous (fun t : ℝ => x+t • a)
        by fun_prop).measurable).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
      rw [Real.norm_eq_abs,abs_of_nonneg (hn _)]
      exact he _
    refine ⟨hi,ih h.2 ?_ (fun x => integral_nonneg fun _ => hn _) (fun x =>
      integral_mono (hi x) (h.1 x) fun _ => he _)⟩
    refine (StronglyMeasurable.integral_prod_right (f:=fun (x : Wind N) (r : ℝ) =>
      g (x+r • a)) ?_).measurable
    exact (hg.comp (show Continuous (fun z : Wind N × ℝ => z.1+z.2 • a)
      by fun_prop).measurable).stronglyMeasurable

omit [DecidableEq I] in
theorem marked_pool (h : Patch A univ l₀) (ha : Coeff A) (hΛ : 0 < Λ)
    (hφ : MildField φ α) (he : α ≤ 1/64) :
    ∃ d : ℝ, 0 < d ∧ ∀ (v : I → Wind N) b (g : Wind N → ℝ), Continuous g →
      (∀ p, g p ∈ Set.Icc (0:ℝ) 2) →
      d * central A Λ v b (fun p => g p * shell φ p) 0 =
        pool l₀ (addFields v b (fun p => g p * shell φ p)) 0 := by
  obtain ⟨d,hd,hh⟩ := common_integral h ha hΛ
  have hm := (common_shell h ha hΛ hφ he).1
  obtain ⟨_,_,hj,_⟩ := hφ
  have hcont : Continuous (shell φ) := by have := jet_cont hj; unfold shell; fun_prop
  refine ⟨d,hd,fun v b g hg hk => ?_⟩
  have hn (p) := mul_nonneg (hk p).1 (shell_pos φ p).le
  have hc : Measurable (fun p => g p * shell φ p) := (hg.mul hcont).measurable
  have h₁ := admits_below (hm.scale 2) hc hn
    (fun p => mul_le_mul_of_nonneg_right (hk p).2 (shell_pos φ p).le)
  rw [(h₁.fields v b).2,addFields,central,mul_sum]
  exact sum_congr rfl fun i _ => by rw [hh _ h₁ hc hn,mul_left_comm]

end Exciton.Boreas.Vortex
