module

public import Exciton.HopLie
public import Exciton.Locality
public import Exciton.Stationary

/-! Only incident edges enter the first and second commutators at zero twist. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Spread

open Weak
variable {X : Type} [DecidableEq X] [Fintype X] {m : ℕ} {x y z v : X}
open Cold
variable {E : Type} [Fintype E] {g : Net X E} {U β r a b : ℝ} {d : ℕ}

def incident (g : Net X E) (x y : X) := (univ : Finset E).filter fun e =>
  (g.src e = x ∨ g.dst e = x) ∨ (g.src e = y ∨ g.dst e = y)

omit [Fintype X] in
theorem incident_le (hs : Sparse g univ d) (x y : X) : (incident g x y).card ≤ 2*d := by
  classical
  rw [incident,filter_or,two_mul]
  exact (card_union_le ..).trans (Nat.add_le_add (hs _) (hs _))

def neighborhood (g : Net X E) (x y : X) :=
  insert x (insert y (((incident g x y).image g.src) ∪ ((incident g x y).image g.dst)))

omit [Fintype X] in
theorem neighborhood_le (hs : Sparse g univ d) (x y : X) :
    (neighborhood g x y).card ≤ 4*d+2 := by
  have h := incident_le hs x y
  refine (card_insert_le ..).trans ((Nat.add_le_add_right ?_ 1))
  refine (card_insert_le ..).trans ?_
  have he := (card_union_le ((incident g x y).image g.src)
    ((incident g x y).image g.dst)).trans (Nat.add_le_add (card_image_le.trans h)
    (card_image_le.trans h))
  omega

theorem flip_bracket {I : Type} [Fintype I] [DecidableEq I] (A B : Mat I) :
    bracket A B = -bracket B A := (neg_sub ..).symm

def stroke (m : ℕ) (u v x y : X) :=
  bracket (O m u v) (O m x y) + bracket (O m v u) (O m x y)

theorem motion_eq (g : Net X E) (U : ℝ) (m : ℕ) (x y : X) :
    bracket (drift g m U 0) (O m x y) =
      ∑ e ∈ incident g x y, g.amp e • stroke m (g.dst e) (g.src e) x y := by
  classical
  have h : walk g m 0 = ∑ e, g.amp e • O m (g.dst e) (g.src e) := by
    simp [walk,weight,Complex.coe_smul]
  rw [flip_bracket,drift,kinetic,h,map_sub,bracket_real,bracket_one,smul_zero,sub_zero,
    map_add,conjTranspose_sum,map_sum,map_sum,neg_add,← sum_neg_distrib,← sum_neg_distrib,
    ← sum_add_distrib]
  simp only [conjTranspose_smul,star_trivial,O_adj,bracket_real,← smul_neg,← smul_add,
    ← flip_bracket,← show ∀ x y u v, stroke m u v x y =
      bracket (O m u v) (O m x y) + bracket (O m v u) (O m x y) from fun _ _ _ _ => rfl]
  refine (sum_subset (subset_univ (incident g x y)) ?_).symm
  intro e he hn
  have ht := mt (fun h => mem_filter.mpr ⟨he,h⟩) hn
  push Not at ht
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := ht
  simp [stroke,lie,h₁,h₂,h₃,h₄]

omit [Fintype E] in
theorem stroke_bound (F : Mat (Fixed X m) →ₗ[ℂ] Mat (Fixed X m))
    (hb : ∀ x y, Bound (F (O m x y)) b) (h : 0 ≤ b) (x y u v : X) :
    Bound (F (stroke m u v x y)) (4*b) := by
  have he (x y u v : X) : Bound (F (bracket (O m u v) (O m x y))) (b+b) := by
    rw [lie,map_sub]
    apply Bound.sub <;> split
    · exact hb _ _
    · rw [map_zero]; exact Bound.zero.mono h
    · exact hb _ _
    rw [map_zero]
    exact Bound.zero.mono h
  rw [stroke,map_add]
  exact ((he x y u v).add (he x y v u)).mono (by linarith)

theorem commutator_bound (hs : Sparse g univ d) (hw : ∀ i, |g.amp i| ≤ a)
    (ha : 0 ≤ a) (F : Mat (Fixed X m) →ₗ[ℂ] Mat (Fixed X m))
    (hb : ∀ x y, Bound (F (O m x y)) b) (h : 0 ≤ b) (U : ℝ) (x y : X) :
    Bound (F (bracket (drift g m U 0) (O m x y))) (8 * d * a * b) := by
  rw [motion_eq,map_sum]
  have hl (e : E) : Bound (F (g.amp e • stroke m (g.dst e) (g.src e) x y)) (a*(4*b)) := by
    rw [← Complex.coe_smul,map_smul,Complex.coe_smul]
    exact ((stroke_bound F hb h ..).real _).mono
      (mul_le_mul_of_nonneg_right (hw e) (by positivity))
  refine (Bound.sum (incident g x y) (fun e _ => hl e)).mono ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (incident_le hs x y))
    (by positivity : 0 ≤ a*(4*b))).trans_eq (by push_cast; ring)

theorem first (hs : Sparse g univ d) (hw : ∀ i, |g.amp i| ≤ a)
    (ha : 0 ≤ a) (U : ℝ) (m : ℕ) (x y : X) :
    Bound (bracket (drift g m U 0) (O m x y)) (8 * d * a) := by
  simpa only [LinearMap.id_apply,mul_one] using
    commutator_bound hs hw ha LinearMap.id (O_bound m) zero_le_one U x y

theorem second (hs : Sparse g univ d) (hw : ∀ i, |g.amp i| ≤ a)
    (ha : 0 ≤ a) (U : ℝ) (m : ℕ) (x y : X) :
    Bound (bracket (drift g m U 0) (bracket (drift g m U 0) (O m x y))) ((8 * d * a)^2) := by
  rw [sq]
  exact commutator_bound hs hw ha _ (first hs hw ha U m) (by positivity) U x y


end Spread

end Exciton
