module

public import Exciton.DriftSum

/-! A large physical cosine at some translate of any displacement. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex.Drift
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open MeasureTheory Filter Topology Real
variable {W U : (Point N → ℝ) → ℝ} {θ : Point N → ℝ} {K ρ : ι → ℝ} {P : ι → ℕ}


theorem Fine.exists_pair [NeZero m] (h : Fine y m W (1+1/200)) (hp : ∀ θ, 0 < W θ) :
    ∃ x, 9/10 ≤ bulkPhase m W x (x+y) := by
  let b (f : Point N → Fin m) := W (gridAngle m f)
  let z := ∑ f, b f
  let V := (Fintype.card (Point N):ℝ)
  have hv : 0 < V := Nat.cast_pos.mpr Fintype.card_pos
  have hz : 0 < z := sum_pos (fun _ _ => hp _) univ_nonempty
  let D (x : Point N) (f : Point N → Fin m) :=
    (1-cos (gridAngle m f x - gridAngle m f (x+y))) * b f
  by_contra! hn
  have he (x) : z/10 ≤ ∑ f, D x f := by
    have hh := (div_lt_iff₀ hz).mp (hn x)
    have hu : ∑ f, D x f = z - ∑ f,
        W (gridAngle m f) * cos (gridAngle m f x - gridAngle m f (x+y)) := by
      simp only [D,sub_mul,one_mul,sum_sub_distrib]
      congr 1
      exact sum_congr rfl fun _ _ => mul_comm ..
    rw [hu]
    linarith only [hh]
  have h₁ : z/10 ≤ (∑ x, ∑ f, D x f) / V := by
    rw [le_div_iff₀ hv,mul_comm]
    simpa only [sum_const,nsmul_eq_mul,card_univ,V] using sum_le_sum (s:=univ) (fun x _ => he x)
  have h₂ : ∑ f, lossFactor y (gridAngle m f) * W (gridAngle m f) =
      z + (∑ x, ∑ f, D x f) / V := by
    simp only [lossFactor,add_mul,one_mul,div_mul_eq_mul_div,sum_mul,sum_add_distrib,← sum_div]
    rw [sum_comm (s:=univ) (t:=univ) (f:=D)]
  unfold Fine at h
  rw [h₂] at h
  change _ ≤ (1+1/200)*z at h
  linarith only [h,h₁,hz]

end Exciton.Boreas.Vortex.Drift
