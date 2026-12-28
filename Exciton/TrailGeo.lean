module

public import Exciton.Trail

/-! An exponential torus volume bound with room to sum several paths. -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
variable {K ρ : ι → ℝ} {ε : ℝ} {L : ℕ} {W : (Point N → ℝ) → ℝ}

namespace Trails
open Spread Knots
variable {i j o : Point N} {n k : ℕ} {e f : Edge N}
    {p : (Edge N → ℝ) → ℝ} {z u v : ℝ}

theorem line_geometric (n : ℕ) [NeZero n] :
    ∑ z : ZMod n, (3/4:ℝ) ^ z.val ≤ 4 := by
  let e : ZMod n ≃ Fin n := Equiv.ofBijective (fun z => ⟨z.val,z.val_lt⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => ZMod.val_injective n (congrArg Fin.val h),by simp [ZMod.card]⟩)
  rw [show ∑ z : ZMod n, (3/4:ℝ) ^ z.val = ∑ j : Fin n, (3/4:ℝ)^j.val from
    e.sum_comp (fun j => (3/4:ℝ)^j.val),Fin.sum_univ_eq_sum_range (fun j => (3/4:ℝ)^j)]
  have ht := geom_sum_mul (3/4:ℝ) n
  linarith [show 0 ≤ (3/4:ℝ)^n by positivity]

theorem circle_geometric (n : ℕ) [NeZero n] :
    ∑ z : ZMod n, (3/4:ℝ) ^ Plane.rad z ≤ 7 := by
  have ht (z : ZMod n) :
      (3/4:ℝ)^Plane.rad z ≤ (3/4:ℝ)^z.val + (3/4:ℝ)^(-z).val - if z = 0 then 1 else 0 := by
    by_cases hz : z = 0
    · subst z; simp [Plane.rad]
    let _ : NeZero z := ⟨hz⟩
    rw [ite_eq_right hz,sub_zero,ZMod.val_neg_of_ne_zero,Plane.rad]
    rcases le_total z.val (n-z.val) with h|h
    · rw [min_eq_left h]; exact le_add_of_nonneg_right (by positivity)
    rw [min_eq_right h]; exact le_add_of_nonneg_left (by positivity)
  refine (sum_le_sum fun z _ => ht z).trans ?_
  have he : ∑ z : ZMod n, (3/4:ℝ)^(-z).val = ∑ z : ZMod n, (3/4:ℝ)^z.val :=
    Equiv.sum_comp (Equiv.neg (ZMod n)) (fun z => (3/4:ℝ)^z.val)
  rw [sum_sub_distrib,sum_add_distrib,he,sum_ite_eq',ite_eq_left (mem_univ _)]
  linarith [line_geometric n]

theorem geometric (x : Point N) :
    ∑ y, (3/4:ℝ) ^ distance x y ≤ 7 ^ Fintype.card ι := by
  let f (i : ι) (z : ZMod (N i)) := (3/4:ℝ)^Plane.rad (z-x i)
  have he (i : ι) : ∑ z, f i z ≤ 7 :=
    ((Equiv.subRight (x i)).sum_comp (fun z => (3/4:ℝ)^Plane.rad z)).le.trans
      (circle_geometric (N i))
  have hf : ∑ y, (3/4:ℝ) ^ distance x y = ∑ y : Point N, ∏ i, f i (y i) := by
    refine sum_congr rfl fun y _ => ?_
    simp only [f,Finset.prod_pow_eq_pow_sum,distance]
  rw [hf,← Fintype.prod_sum f]
  have ht : (∏ i, ∑ z, f i z) ≤ ∏ _ : ι, (7:ℝ) :=
    prod_le_prod₀ (fun i _ => sum_nonneg fun _ _ => by unfold f; positivity)
      (fun i _ => he i)
  rwa [prod_const,card_univ] at ht

def fall (i j : Point N) := (3/4:ℝ)^distance i j

def volume (ι : Type) [Fintype ι] := (7:ℝ)^Fintype.card ι

theorem volume_nn (ι : Type) [Fintype ι] : 0 ≤ volume ι := by unfold volume; positivity

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem fall_nn (i j : Point N) : 0 ≤ fall i j := by unfold fall; positivity

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem fall_le (i j : Point N) : fall i j ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem fall_rev (i j : Point N) : fall i j = fall j i := by rw [fall,fall,flip]

theorem chain (i j o : Point N) :
    fall i j * fall j o ≤ fall i o := by
  rw [fall,fall,fall,← pow_add]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (tri i j o)

end Trails

end Torus

end Exciton
