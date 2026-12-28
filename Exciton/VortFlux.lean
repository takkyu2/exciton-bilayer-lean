module

public import Exciton.VortCut

/-! An integer circulation visible on one slice costs energy in the annulus alone. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


abbrev Faces (N : ι → ℕ) := Point N → ι → ι → ℤ
abbrev Lines (N : ι → ℕ) := ι → Point N → ℤ

def rcurl (b : ι → Point N → ℝ) (x : Point N) (i j : ι) :=
  fd (b j) i x - fd (b i) j x

def curl (b : Lines N) : Faces N :=
  fun x i j => b j (x+Torus.unit N i) - b j x - (b i (x+Torus.unit N j) - b i x)

def realizes (b : ι → Point N → ℝ) (q : Faces N) (S : Finset (Point N)) :=
  ∀ x ∈ S, ∀ i j, rcurl b x i j = (q x i j : ℝ)

def onSites (q : Faces N) (X : Finset (Point N)) := ∀ x ∉ X, q x = 0

open Classical in
def flux (q : Faces N) (z : Point N) (i j : ι) :=
  ∑ x, if sliceAt z i j x then q x i j else 0

def neutral (q : Faces N) := ∀ z i j, flux q z i j = 0

def strength (b : ι → Point N → ℝ) (x : Point N) := ∑ i, (b i x)^2

def cost (b : ι → Point N → ℝ) (X : Finset (Point N)) := ∑ x ∈ X, strength b x

variable {b : ι → Point N → ℝ} {q : Faces N}

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem strength_nn (b : ι → Point N → ℝ) (x) : 0 ≤ strength b x :=
  sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem cost_nn (b : ι → Point N → ℝ) (S) : 0 ≤ cost b S :=
  sum_nonneg fun _ _ => strength_nn _ _

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem cost_mono (b : ι → Point N → ℝ) (h : X ⊆ Y) : cost b X ≤ cost b Y :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => strength_nn _ _

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem single_sq (b : ι → Point N → ℝ) (x : Point N) (i : ι) :
    (b i x)^2 ≤ strength b x :=
  single_le_sum (f:=fun k => (b k x)^2) (fun _ _ => sq_nonneg _) (mem_univ i)

theorem flap_flux (he : realizes b q (ball o (5*r))) (hs : onSites q (ball o r))
    (z : Point N) (i j : ι) :
    (∑ x, rcurl b x i j * flap o z i j r x) = r * (flux q z i j : ℝ) := by
  classical
  rw [flux,Int.cast_sum,mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases hx : distance o x ≤ r
  · rw [he x (mem_ball.mpr (by omega)) i j,flap_near (by omega : distance o x ≤ 3*r)]
    split <;> simp [mul_comm]
  rw [hs x (fun h => hx (mem_ball.mp h))]
  by_cases ht : distance o x ≤ 5*r
  · rw [he x (mem_ball.mpr ht) i j,hs x (fun h => hx (mem_ball.mp h))]
    simp
  simp [flap_far (by omega : 4*r ≤ distance o x)]

theorem ring_test (hr : 0 < r) (b : ι → Point N → ℝ) (o z : Point N) (i j : ι) :
    (∑ x, rcurl b x i j * flap o z i j r x)^2 ≤
      484 * (r:ℝ)^2 * cost b (ringSet o z i j r) := by
  let f := flap o z i j r
  let g (x : Point N) := b j x * bd f i x - b i x * bd f j x
  let S := ringSet o z i j r
  have h₁ (x) := flap_bd o z i j i hr (.inl rfl) x
  have h₂ (x) := flap_bd o z i j j hr (.inr rfl) x
  have he : (∑ x, rcurl b x i j * f x) = ∑ x ∈ S, g x := by
    simp only [rcurl,sub_mul,sum_sub_distrib,adj]
    rw [← sum_sub_distrib]
    refine (sum_subset (subset_univ S) ?_).symm
    intro x _ hx
    simp only [f,(h₁ x).2 hx,(h₂ x).2 hx,mul_zero,sub_zero]
  have hs (x) : (g x)^2 ≤ 4 * strength b x := by
    have aux (i a : ι) (h : |bd f a x| ≤ 1) :
        (b i x * bd f a x)^2 ≤ strength b x := by
      rw [mul_pow]
      refine le_trans ?_ (single_sq b x i)
      exact mul_le_of_le_one_right (sq_nonneg _) (by
        simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2)
    unfold g
    nlinarith only [aux j i (h₁ x).1,aux i j (h₂ x).1,
      sq_nonneg (b j x * bd f i x + b i x * bd f j x)]
  have hc := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) g
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hc
  rw [he]
  have hb : (S.card:ℝ) ≤ 121*(r:ℝ)^2 := by exact_mod_cast ring_count o z i j hr
  have hk : ∑ x ∈ S, (g x)^2 ≤ 4 * cost b S := by
    rw [cost,mul_sum]; exact sum_le_sum fun x _ => hs x
  exact hc.trans ((mul_le_mul hb hk (by positivity) (by positivity)).trans (by unfold S; ring_nf; exact le_rfl))

theorem ring_energy (hr : 0 < r) (he : realizes b q (ball o (5*r)))
    (hs : onSites q (ball o r)) (hn : ¬ neutral q) :
    ∃ z i j, 1 ≤ 484 * cost b (ringSet o z i j r) := by
  unfold neutral at hn
  push Not at hn
  obtain ⟨z,i,j,h⟩ := hn
  have hf : 1 ≤ (flux q z i j : ℝ)^2 := by
    have : 1 ≤ (flux q z i j)^2 := by
      have hi := sq_pos_of_ne_zero h
      omega
    exact_mod_cast this
  have hh := ring_test hr b o z i j
  rw [flap_flux he hs,mul_pow] at hh
  refine ⟨z,i,j,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ)^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_left hf (sq_nonneg (r:ℝ)),hh]

end Exciton.Boreas.Vortex
