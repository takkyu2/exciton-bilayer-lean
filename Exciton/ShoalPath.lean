module

public import Exciton.ReefWound

/-! Rooted shortest-path coordinates and arbitrary integer periods in any target space. -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]

namespace Trails
open Spread Knots
variable {ε : ℝ} {W : (Point N → ℝ) → ℝ} {i : Point N} {k : ℕ}


variable {A B : Edge N → ℝ} {t u : Point N → ℝ} {j : Point N} {E : Type}
    {G : (Point N → ℝ) → E}

theorem many_periods {I : Type} [DecidableEq I] [Fintype I] {F : (I → ℝ) → E}
    (hp : ∀ x i, F (x+Pi.single i (2*Real.pi)) = F x) (v : I → ℝ) (z : I → ℤ) :
    F (fun i => v i - z i * (2*Real.pi)) = F v := by
  have h (i : I) : Function.Periodic F (Pi.single i (2*Real.pi)) := fun w => hp w i
  have he (S : Finset I) : F (v - ∑ i ∈ S, z i • Pi.single i (2*Real.pi)) = F v := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [sum_insert hi,add_comm,← sub_sub,((h i).zsmul (z i)).sub_eq,ih]
  refine Eq.trans (congrArg F ?_) (he univ)
  funext i
  rw [Pi.sub_apply,Finset.sum_apply,sum_eq_single i]
  · simp [zsmul_eq_mul]
  · intro j _ hj; simp [Pi.single_eq_of_ne hj.symm]
  simp

def rooted (i : Point N) (A : Edge N → ℝ) (j : Point N) := read i j A

theorem rooted_add (i : Point N) (A B : Edge N → ℝ) :
    rooted i (A+B) = rooted i A + rooted i B :=
  funext fun j => (read_integral i j).add A B

theorem rooted_period (i : Point N)
    (hp : ∀ x j, G (x+Pi.single j (2*Real.pi)) = G x) (A : Edge N → ℝ) (e : Edge N) :
    G (rooted i (A+Pi.single e (2*Real.pi))) = G (rooted i A) := by
  rw [rooted_add]
  have he (j : Point N) : ∃ n : ℤ, rooted i (Pi.single e (2*Real.pi)) j = -(n * (2*Real.pi)) := by
    unfold rooted
    rcases (read_integral i j).step e (2*Real.pi) with h|⟨_,_,_,h|h⟩
    · exact ⟨0,by simp [h]⟩
    · exact ⟨-1,by simp [h]⟩
    exact ⟨1,by simp [h]⟩
  choose z hz using he
  refine Eq.trans (congrArg G ?_) (many_periods hp (rooted i A) z)
  funext j
  rw [Pi.add_apply,hz,sub_eq_add_neg]

theorem Wound.root (ha : Wound A t) (i : Point N)
    (hp : ∀ x j, G (x+Pi.single j (2*Real.pi)) = G x)
    (hs : ∀ x a, G (fun o => x o + a) = G x) :
    G (rooted i A) = G t := by
  obtain ⟨z,rfl⟩ := ha
  have he := many_periods (F:=fun B => G (rooted i B)) (rooted_period i hp) (slope t) z
  rw [he]
  refine Eq.trans (congrArg G ?_) (hs t (-(t i)))
  funext j
  rw [rooted,(read_integral i j).on_slope,sub_eq_add_neg]

end Trails

end Torus


end Exciton
