module

public import Exciton.DeskSign

/-! Nonvanishing and a positive mesh average determine the sign of every real angular sample. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Desk

open Coupled
open scoped ComplexConjugate ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {H : Mat (Word X)} {n : ℕ} {θ φ : I → ℂ}
    (f : (i : I) → X i → ℝ) (R : ∀ i, ℂ → Mat (X i))

omit [Fintype I] [DecidableEq I] in
theorem same_sign {F : (I → ℂ) → ℂ} (hc : Continuous F)
    (hs : ∀ x : I → ℂ, (∀ i, (x i : ℂ).im = 0) → (F x).im = 0)
    (hn : ∀ x : I → ℂ, (∀ i, (x i : ℂ).im = 0) → F x ≠ 0)
    (ht : ∀ i, (θ i).im = 0) (hp : ∀ i, (φ i).im = 0)
    (h : (F θ).re ≤ 0) : (F φ).re ≤ 0 := by
  by_contra! he
  let g (t : ℝ) (i : I) := ((1:ℂ)-t)*θ i + t*φ i
  have he₀ : g 0 = θ := by funext i; simp [g]
  have he₁ : g 1 = φ := by funext i; simp [g]
  have hr (t : ℝ) (i : I) : (g t i).im = 0 := by simp [g,Complex.mul_im,ht,hp]
  have hg : Continuous (fun t => (F (g t)).re) := by
    apply Complex.continuous_re.comp
    exact hc.comp (show Continuous g by unfold g; fun_prop)
  obtain ⟨t,_,hk⟩ := intermediate_value_Icc (zero_le_one' ℝ) hg.continuousOn
    (show (0:ℝ) ∈ Set.Icc (F (g 0)).re (F (g 1)).re from by rw [he₀,he₁]; exact ⟨h,he.le⟩)
  exact hn _ (hr t) (Complex.ext hk (hs _ (hr t)))

theorem sample_pos (hr : ∀ i, ∑ j, R i (mesh n j) = (n:ℂ) • (1:Mat (X i)))
    (hc : ∀ i, Continuous (R i)) (hs : ∀ i z, Complex.im z = 0 → (R i z).IsHermitian)
    (h : H.IsHermitian) (hp : 0 < H.trace.re) (h₀ : 0 < n)
    (hn : ∀ θ : I → ℂ, (∀ i, (θ i : ℂ).im = 0) → matrixSample f R 0 0 θ H ≠ 0)
    (ht : ∀ i, (θ i).im = 0) : 0 < (matrixSample f R 0 0 θ H).re := by
  by_contra! he
  have hu (p : I → Fin n) : (matrixSample f R 0 0 (mesh n ∘ p) H).re ≤ 0 :=
    same_sign (sample_cont f R hc H) (fun _ hx => sample_real f R hs hx h)
      hn ht (fun i => real_mesh n (p i)) he
  have hv := sum_nonpos (s:=univ) (fun p _ => hu p)
  rw [← Complex.re_sum,sample_total f R hr,← Complex.ofReal_natCast,← Complex.ofReal_pow,
    Complex.re_ofReal_mul] at hv
  exact (not_le.mpr (by positivity)) hv

end Desk

end Exciton
