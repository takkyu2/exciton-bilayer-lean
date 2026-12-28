module

public import Exciton.GaleClean

/-! Average the two exceptional endpoint sets over translations of a fixed displacement. -/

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

theorem average_sites {v : Point N → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hX : (X.card:ℝ) ≤ (Fintype.card (Point N):ℝ)/5000)
    (y : Point N) (hv : ∀ x, v x ≤ 2*M)
    (h : ∀ x, x ∉ X → x+y ∉ X → v x ≤ 1/125000*M) :
    (∑ x, v x) / Fintype.card (Point N) ≤ 1/1000*M := by
  classical
  let g (x : Point N) := if x ∈ X then 2*M else 0
  have hg (x) : 0 ≤ g x := by unfold g; split <;> positivity
  have hh (x) : v x ≤ 1/125000*M + g x + g (x+y) := by
    by_cases hx : x ∈ X
    · have he : g x = 2*M := by simp [g,hx]
      linarith only [hv x,he,hg (x+y),hM]
    by_cases hy : x+y ∈ X
    · have he : g (x+y) = 2*M := by simp [g,hy]
      linarith only [hv x,he,hg x,hM]
    linarith only [h x hx hy,hg x,hg (x+y)]
  have hu : ∑ x, g x = (X.card:ℝ)*(2*M) := by
    unfold g
    rw [← sum_filter,show univ.filter (fun x => x ∈ X) = X by ext; simp,sum_const,nsmul_eq_mul]
  apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos)).mpr
  refine (sum_le_sum (fun x _ => hh x)).trans ?_
  have hs : ∑ x, g (x+y) = ∑ x, g x := Equiv.sum_comp (Equiv.addRight y) g
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,
    hs,hu]
  nlinarith only [mul_le_mul_of_nonneg_right hX hM,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Point N))) hM]

def gaugeLoss (A : ι → ℝ) (Λ : ℝ) (y : Point N) (p : Wind N) :=
  1 + (∑ x, deficit A Λ x (x+y) p) / Fintype.card (Point N)

theorem gauge_range (A : ι → ℝ) (Λ : ℝ) (y : Point N) (p : Wind N) :
    gaugeLoss A Λ y p ∈ Set.Icc (1:ℝ) 3 := by
  have hh : 0 < (Fintype.card (Point N):ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨le_add_of_nonneg_right (div_nonneg (sum_nonneg fun _ _ => (deficit_range ..).1)
    hh.le),?_⟩
  unfold gaugeLoss
  apply add_le_of_le_sub_left
  rw [div_le_iff₀ hh]
  refine (sum_le_card_nsmul _ _ 2 (fun _ _ => (deficit_range ..).2)).trans ?_
  rw [card_univ,nsmul_eq_mul]; linarith

theorem gauge_cont (A : ι → ℝ) (Λ : ℝ) (y : Point N) : Continuous (gaugeLoss A Λ y) :=
  continuous_const.add ((continuous_finsetSum _ (fun x _ => deficit_cont A Λ x (x+y))).div_const _)

end Exciton.Boreas.Vortex
