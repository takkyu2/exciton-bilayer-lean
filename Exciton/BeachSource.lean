module

public import Exciton.BeachStem
public import Exciton.FloeInterior

/-! Uniform square bounds for the weighted source and the dual point insertion. -/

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

variable {F : List (ℕ × Packet N)} {L : List (Packet N)}
    {a : ι} {c : Row F → Point N} {e : Row F → Edges N} {J : Type} [Fintype J]

variable {z₁ z₂ : Wind N} {U₀ V₀ : Wind N → ℂ} {F₁ F₂ : ℕ → Finset (Point N)}
    {Z₁ : Set (Point N × ℕ)} {S : Finset (Point N)} {l₁ : List (Wind N)}
    {I : Type} [Fintype I] {Q : I → Wind N} {k₀ : I → ℝ}
    {G₁ : Wind N → Wind N} {H₁ : Wind N → Wind N →ₗ[ℝ] Wind N}

theorem point_dual (hr : Rings S x y F₁ F₂) (n : ℕ) :
    ‖weight (fun z => (twinWeight F₁ F₂ n z)⁻¹) (pointSource x y)‖ ≤ signalError n := by
  have hp := signalError_pos n
  apply le_of_sq_le_sq _ hp.le
  rw [pointSource,stem_norm]
  have hz (z : Point N) :
      ((twinWeight F₁ F₂ n z)⁻¹ * (if z = x ∨ z = y then (1:ℝ)/10^15 else 0))^2 ≤
        (if z = x then (signalError n/2)^2 else 0) +
        (if z = y then (signalError n/2)^2 else 0) := by
    by_cases h : z = x ∨ z = y
    · have hm : z ∈ both F₁ F₂ (0+2) := by
        rcases h with rfl|rfl
        · exact mem_union_left _ ((hr.left _).1 (by simp [mem_ball]))
        exact mem_union_right _ ((hr.right _).1 (by simp [mem_ball]))
      have he := twin_inverse (n:=n) (m:=0) (Or.inr hm)
      rw [Pi.inv_apply] at he
      rw [ite_eq_left h,mul_pow]
      apply (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans
      have hh : (8 * Boreas.gain 0 n)^2 * ((1:ℝ)/10^15)^2 ≤ (signalError n/2)^2 := by
        unfold signalError
        linarith only [sq_nonneg (Boreas.gain 0 n)]
      refine hh.trans ?_
      rcases h with h|h
      · rw [ite_eq_left h]; exact le_add_of_nonneg_right (by split <;> positivity)
      rw [ite_eq_left h]; exact le_add_of_nonneg_left (by split <;> positivity)
    push Not at h
    simp [h.1,h.2]
  refine (sum_le_sum (fun z _ => hz z)).trans ?_
  rw [sum_add_distrib,sum_ite_eq',sum_ite_eq',ite_eq_left (mem_univ _),ite_eq_left (mem_univ _)]
  linarith only [sq_nonneg (signalError n)]

theorem sources (hd : Fintype.card ι = 2) (hw : regular N) (hb : broad N)
    (A : ι → ℝ) (x y : Point N) :
    Controlled A x y (uniformSource N) (pointSource x y) := by
  refine ⟨uniform_still A N,fun _ he => point_still A he,fun S F G hr n hn =>
    ⟨?_,point_dual hr n⟩⟩
  obtain ⟨i,_,_⟩ := axes (le_of_eq hd.symm)
  have he := hr.spatial hd hb ((rad_mono hn).trans (rank_fits hw le_rfl i))
  apply le_of_sq_le_sq _ (by norm_num)
  rw [uniformSource,stem_norm]
  simp only [mul_pow,← sum_mul,div_pow,one_pow,sq_sqrt (zero_le_one.trans (sizeR_one N))]
  have hp := zero_lt_one.trans_le (sizeR_one N)
  rw [← mul_div_assoc,mul_one,div_le_iff₀ hp]
  change ∑ z, twinWeight F G n z ^ 2 ≤ 2 * sizeR N at he
  linarith only [he,hp]

end Exciton.Boreas.Vortex
