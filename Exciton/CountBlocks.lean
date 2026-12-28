module

public import Exciton.Detect

/-! Both particle and hole counts are preserved on the full space. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Magnet

open Cold
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B C D K : Mat I} {V : Mat J} {v : J → ℂ} {r : ℝ}
open Spread Weak
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {m : ℕ}
    {g : Net X E} {U e : ℝ} {M : Mat (Fixed X m)} {x y z : X} {a b : Fixed X m}
variable {s t : Finset X} {c : Fixed X (m+1)} {σ : X → ℂ}

variable {L : Finset X}
variable {F T : Mat (Finset X)} {v' : Fock X → ℂ}

variable {D' T' : Type} [Fintype D'] {χ : I → T'}

def Conserves (χ : I → T') (A : Mat I) := ∀ i j, A i j ≠ 0 → χ i = χ j

omit [Fintype I] [DecidableEq I] in
theorem Conserves.add (ha : Conserves χ A) (hb : Conserves χ B) : Conserves χ (A+B) := by
  intro i j h
  by_cases hz : A i j = 0
  · apply hb; simpa [hz] using h
  exact ha _ _ hz

omit [Fintype I] [DecidableEq I] in
theorem Conserves.neg (ha : Conserves χ A) : Conserves χ (-A) :=
  fun i j h => ha i j (by simpa using h)

omit [Fintype I] [DecidableEq I] in
theorem Conserves.sub (ha : Conserves χ A) (hb : Conserves χ B) : Conserves χ (A-B) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

omit [Fintype I] [DecidableEq I] in
theorem Conserves.smul (ha : Conserves χ A) (r : ℝ) : Conserves χ (r • A) :=
  fun i j h => ha i j (by intro hz; simp [hz] at h)

omit [Fintype I] [DecidableEq I] in
theorem Conserves.adj (ha : Conserves χ A) : Conserves χ Aᴴ :=
  fun i j h => (ha j i (by simpa using h)).symm

omit [Fintype I] [DecidableEq I] in
theorem Conserves.sum {B : D' → Mat I} (h : ∀ x, Conserves χ (B x)) :
    Conserves χ (∑ x, B x) := by
  intro i j hh
  rw [Matrix.sum_apply] at hh
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero hh
  exact h _ _ _ hx

omit [Fintype I] in
theorem Conserves.one (χ : I → T') : Conserves χ 1 := by
  intro i j h
  by_cases hi : i = j
  · rw [hi]
  simp [hi] at h

def counts (s : Fock X) := (s.1.card,s.2.card)

omit [Fintype X] [DecidableEq X] in
theorem Conserves.cross (ha : Conserves Finset.card F) (hb : Conserves Finset.card T) :
    Conserves counts (Exciton.cross F T) := by
  intro i j hh
  rw [Exciton.cross,kroneckerMap_apply,bar_apply] at hh
  exact Prod.ext (ha _ _ (left_ne_zero_of_mul hh))
    (hb _ _ (by simpa using right_ne_zero_of_mul hh))

theorem atHalf_conserves (hg : Proper g) (U : ℝ) : Conserves counts (atHalf g U) := by
  have hop (x y : X) : Conserves Finset.card (singleHop x y) := fun _ _ => singleHop_preserves
  have hw : Conserves Finset.card (oneWay g) := Conserves.sum fun i => (hop _ _).smul _
  have hd : Conserves Finset.card (drive g U) :=
    (hw.add hw.adj).sub ((Conserves.sum fun x => hop x x).smul _)
  rw [← neg_neg (atHalf g U),atHalf_generator hg]
  exact (((hd.cross (.one _)).add ((Conserves.one _).cross hd)).add
    ((Conserves.sum fun x => (hop x x).cross (hop x x)).smul _)).neg

omit [DecidableEq I] in
theorem Conserves.filter {w : I → ℂ} (ha : Conserves χ A) (he : A *ᵥ w = e • w)
    (p : T' → Prop) [DecidablePred p] :
    let v (i : I) := if p (χ i) then w i else 0
    A *ᵥ v = e • v := by
  intro v
  funext i
  by_cases h : p (χ i)
  · have ht : (A *ᵥ v) i = (A *ᵥ w) i := by
      refine sum_congr rfl fun j _ => ?_
      by_cases hz : A i j = 0
      · simp [hz]
      simp [v,← ha i j hz,h]
    rw [ht,he,Pi.smul_apply,Pi.smul_apply,show v i = w i from ite_eq_left h]
  rw [Pi.smul_apply,show v i = 0 from ite_eq_right h,smul_zero]
  refine sum_eq_zero fun j _ => ?_
  by_cases hz : A i j = 0
  · simp [hz]
  simp [v,← ha i j hz,h]

theorem neutrality (hg : Proper g) (hu : 0 < U)
    (he : atHalf g U *ᵥ v' = bottom (atHalf_hermitian g U) • v')
    (hne : s.card ≠ t.card) : v' (s,t) = 0 := by
  let F : Mat (Finset X) := Matrix.of fun a b => if a.card ≠ b.card then v' (a,b) else 0
  have ht : FirstAll g U F :=
    (atHalf_conserves hg U).filter he (fun i => i.1 ≠ i.2)
  have hz := no_off_diagonal hg hu ht (fun i => by simp [F])
  simpa [F,hne] using congrArg (fun A : Mat (Finset X) => A s t) hz

end Magnet

end Exciton
