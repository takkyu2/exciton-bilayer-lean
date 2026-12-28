module

public import Exciton.CoveSigns

/-! Combine the near sign sum with all terminal packets and windings. -/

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

variable {F₁ F₂ : ℕ → Finset (Point N)} {k : ℕ} {τ : Label}
    {z₀ : J × (ι → ℤ)}

theorem Tail.comet_sum (T : Tail L J) (h : Ready B D R F L) (ha : Coeff A)
    (hc : Cold B D R Λ) (hb : broad N) (hn : n ≤ lastStage N) :
    ∃ v, HasSum (comet A Λ T n) v ∧ v ≤ 1+leakage := by
  have hg := T.tilt_gap h ha hc hb hn
  obtain ⟨c,hc'⟩ := hg.far
  have he (z) : comet A Λ T n z ≤ 1 * Glaze.decay (z.2-c z.1) := by
    rw [one_mul]
    apply le_trans _ (exp_decay _)
    rw [comet,exp_le_exp]
    have hh := hg.weak hc' z
    rw [Function.comp_apply] at hh
    unfold remnant
    linarith only [hh]
  obtain ⟨v,hv,_⟩ := has_decay c zero_le_one (fun _ => (exp_pos _).le) he
  refine ⟨v,hv,?_⟩
  simpa only [mul_one] using gap_charge hg T.small ha.dim hv zero_le_one (fun z =>
    by rw [one_mul]; exact le_rfl)

theorem Tail.cost_sum [DecidableEq I] (T : Tail L J) (h : Ready B D R F L) (ha : Coeff A)
    (hc : Cold B D R Λ) (hb : broad N) (hn : n ≤ lastStage N) (hd : SparseTimes d₀) :
    ∃ v, HasSum (fun z => ∑ σ : I → Label, pieceCost A Λ T d₀ n σ z) v ∧
      v ≤ 1+1/1000000 := by
  obtain ⟨v,hv,hh⟩ := T.comet_sum h ha hc hb hn
  have hv' := (hv.mul_left (∑ σ, exp (-nearDrop d₀ σ)))
  simp only [sum_mul] at hv'
  refine ⟨_,hv',?_⟩
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans
    ((mul_le_mul_of_nonneg_right (near_sum hd)
      (by have := leakage_pos; positivity)).trans (by norm_num [leakage]))

end Exciton.Boreas.Vortex
