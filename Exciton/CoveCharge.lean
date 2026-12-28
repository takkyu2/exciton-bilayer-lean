module

public import Exciton.CoveTilt

/-! Every nonzero near choice pays for displacement and a summable residual weight. -/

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

variable {I : Type} [Fintype I] {d₀ : I → ℕ} {V : I → Label → Wind N}
    {f₀ : I → Label → ℝ} {c₀ : I → Point N}
    {T : Tail L J} {σ : I → Label} {r₀ : Wind N → ℝ}

def shiftRate (k : ℕ) (s : Label) := bias ((k:ℝ)+2) s
def dropRate (k : ℕ) (s : Label) := bias ((k:ℝ)+62) s

def charge (d₀ : I → ℕ) (f₀ : I → Label → ℝ) (i : I) (s : Label) :=
  3*(-f₀ i s+shiftRate (d₀ i) s+dropRate (d₀ i) s)

theorem Suite.row_cost (hs : Suite A Λ a F c e) (h : Ready B D R F L) (hc : Cold B D R Λ)
    (i : Row F) (s : Label) :
    charge (genAt F) (fees F) i s ≤ ‖whole A N (shifts A Λ F e i s)‖^2/2-2 ∨
      (charge (genAt F) (fees F) i s = 0 ∧ shifts A Λ F e i s = 0) := by
  have ha := hs.waves.coef
  let u := lift A Λ (e i) (packAt F i).val.2
  have hu : realizes (recover A Λ (whole A N u)) (packAt F i).val.1 univ := by
    intro x hx j k
    rw [recover_whole ha hc.positive,show recover A Λ u = e i from recover_lift ha hc.positive ..]
    exact (hs.integer i).realizes x hx j k
  have hh : (packAt F i).fee + stepAt F i + 1024 ≤ ‖whole A N u‖^2 / 64 :=
    (h.frozen.good _ (F.get_mem i)).projected_fee hc.start ha hc.positive hc.large hc.marked hu
  have ht : 2*(genAt F i:ℝ) ≤ stepAt F i := by
    exact_mod_cast (show 2*genAt F i ≤ stepAt F i by unfold genAt generation; omega)
  have hk : 3*((packAt F i).fee + ((genAt F i:ℝ)+2) + ((genAt F i:ℝ)+62)) ≤
      ‖whole A N u‖^2/2-2 := by
    linarith only [hh,ht,sq_nonneg ‖whole A N u‖]
  rcases s with _|(_|_)
  · right; simp [charge,shiftRate,dropRate,fees,shifts,bias,signed]
  · left; simp only [charge,shiftRate,dropRate,fees,shifts,bias,signed,neg_neg,map_neg,norm_neg]
    exact hk
  left; simp only [charge,shiftRate,dropRate,fees,shifts,bias,signed,neg_neg]
  exact hk

theorem Suite.ahead (hs : Suite A Λ a F c e) (h : Ready B D R F L) (hc : Cold B D R Λ) :
    ClearAhead c (genAt F) := by
  intro i j hn hj
  have ha : 2100000 ≤ min (stepAt F i) (stepAt F j) :=
    le_min (h.frozen.stage hc i).1 (h.frozen.stage hc j).1
  have he := gap_scale ha
  unfold genAt at hj ⊢
  rw [generation_mono.map_min,min_eq_left hj] at he
  have := h.frozen.spaced hn (hs.inside i) (hs.inside j)
  omega

end Exciton.Boreas.Vortex
