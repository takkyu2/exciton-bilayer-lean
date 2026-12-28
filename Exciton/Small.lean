module

public import Exciton.Locality

/-! Uniform and explicit smallness constants. Up to six incident bonds and complex bond multipliers of modulus four are allowed. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Orbital Weak

def scale : ℝ := 1/10000000000
theorem scale_pos : 0 < scale := by norm_num [scale]

variable {X E : Type} [Fintype X] [DecidableEq X] {d : Pairing X}
    {g : Net X E} {Ω : Finset E} {x y : X} {u : Mode X} {p : Bool}
    {K : Op (Mode X)} {z : Source} {β U : ℝ} {A B : E → ℝ} {w : ℂ} {l : E → ℂ}

structure Small (g : Net X E) (Ω : Finset E) (U : ℝ) : Prop where
  degree : Sparse g Ω 6
  hop : ∀ i ∈ Ω, |g.amp i| ≤ scale
  onsite : |U| ≤ scale

def Within (Ω : Finset E) (A B : E → ℝ) (w : ℂ) (l : E → ℂ) :=
  (∀ i ∈ Ω, |A i| ≤ 1) ∧ (∀ i ∈ Ω, |B i| ≤ 1) ∧ ‖w‖ ≤ 1 ∧ ∀ i ∈ Ω, ‖l i‖ ≤ 4

theorem local_cost (d : Pairing X) (K : Op (Mode X)) (u : Mode X) (p : Bool) :
    Cost K 0 (bracket (bit u p) (∑ x, interaction d x)) 2176 := by
  let S := ({u.1,d.mate u.1} : Finset X)
  have hs : (S.card : ℝ) ≤ 2 := by exact_mod_cast card_le_two
  rw [map_sum,← sum_subset (subset_univ S) (by
    intro x _ hx
    exact away_interaction (by simpa [S,Away] using hx) p)]
  apply (Cost.sum S (g := fun _ => 4 * 272)
    (fun i _ => (cost_interaction K d i).commutator u p)).mono
  rw [sum_const,nsmul_eq_mul]
  linarith

variable [DecidableEq E] in
theorem weak_cost (d : Pairing X) (K : Op (Mode X)) (u : Mode X) (p : Bool)
    (hs : Small g Ω U) (ha : Within Ω A B w l) :
    Cost K 0 (bracket (bit u p) (∑ i ∈ Ω, l i • edge d g A B w i)) (36864 * scale) := by
  let S := atEnds g Ω u.1 ∪ atEnds g Ω (d.mate u.1)
  have hc : (S.card:ℝ) ≤ 12 := by
    exact_mod_cast (card_union_le ..).trans (Nat.add_le_add (hs.degree u.1) (hs.degree (d.mate u.1)))
  have hi : S ⊆ Ω := union_subset (filter_subset ..) (filter_subset ..)
  rw [map_sum,← sum_subset hi (by
    intro i h hn
    simp only [S,mem_union,atEnds,mem_filter,h,true_and,not_or] at hn
    rw [map_smul,away_edge ⟨hn.1.2,hn.2.2⟩ ⟨hn.1.1,hn.2.1⟩,smul_zero])]
  refine (Cost.sum S (g := fun _ => 3072 * scale) ?_).mono ?_
  · intro i h
    have h' := hi h
    have he := cost_edge K d g (ha.1 i h') (ha.2.1 i h') ha.2.2.1
    apply ((he.smul (l i)).commutator u p).mono
    have := mul_le_mul (ha.2.2.2 i h') (hs.hop i h') (abs_nonneg _) (by norm_num)
    linarith
  rw [sum_const,nsmul_eq_mul]
  unfold scale
  linarith

theorem Small.mild (hs : Small g Ω U) (ha : Within Ω A B w l) (d : Pairing X) :
    Mild (drive d g Ω U A B w l) := by
  classical
  intro K u p
  rw [drive,map_sub,← Complex.coe_smul,map_smul]
  refine ((weak_cost d K u p hs ha).sub ((local_cost d K u p).smul (U:ℂ))).mono ?_
  rw [Complex.norm_real,Real.norm_eq_abs]
  have := hs.onsite
  unfold scale at *
  linarith

def model (d : Pairing X) (g : Net X E) (Ω : Finset E) (U : ℝ) (A B : E → ℝ)
    (w : ℂ) (l : E → ℂ) := freeGen d + drive d g Ω U A B w l

theorem model_moves (d : Pairing X) (g : Net X E) (Ω : Finset E) (U : ℝ) (A B : E → ℝ)
    (w : ℂ) (l : E → ℂ) : Moves d (model d g Ω U A B w l) 0 :=
  (Moves.diag _).add (drive_moves d g Ω U A B w l)

theorem Small.control (hs : Small g Ω U) (ha : Within Ω A B w l) (hb : 2000 ≤ β)
    (hz : Strip β z) (d : Pairing X) :
    let W := shifted d (model d g Ω U A B w l) β z
    partition W β ≠ 0 ∧ Envelope W β ‖partition W β‖ :=
  (hs.mild ha d).bound hb hz d

end Exciton.Cold
