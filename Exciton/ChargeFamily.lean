module

public import Exciton.InteriorGap
public import Exciton.UniformPressure

/-! One fixed charge gap and hopping interval for every packing built from a finite list of strong graphs. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β : ℝ}
variable {π : Z → T} {G : Links T ι} {g : Net Z R} {a : T} {i j : ι}
    {α : R → ι} {r : R} {θ : R → ℝ} {S : Mat (Finset Z)} {W : Mat (Fock Z)}


variable {κ Y : Type} [Fintype κ] (K : κ → Island Y U)


def maxIsland := ∑ i, Fintype.card (K i).X

omit [Fintype Z] [Fintype T] [DecidableEq T] [DecidableEq Z] in
theorem repeat_size (τ : T → κ) (e : Tiles K τ ≃ Z) (a : T) :
    Fintype.card ((repeatAt K τ e).piece a).X ≤ maxIsland K :=
  single_le_sum (f:=fun i => Fintype.card (K i).X) (fun _ _ => Nat.zero_le _) (mem_univ (τ a))

theorem uniform_gap (p d : ℕ) :
    ∃ ν ε : ℝ, 0 < ν ∧ 0 < ε ∧
    ∀ {T Z R : Type} [Fintype T] [Fintype Z] [Fintype R]
      [Nonempty T] [DecidableEq T] [DecidableEq Z]
      (τ : T → κ) (e : Tiles K τ ≃ Z) (g : Net Z R) (t : ℝ) (m : ℕ),
      Crossing (repeatAt K τ e).label g → Cap (repeatAt K τ e).label g d →
      (∀ r, |g.amp r| ≤ 1) → |t| ≤ ε → (repeatAt K τ e).margin m p →
      let G := (repeatAt K τ e).assemble g t
      (∀ n k, n ≤ Fintype.card Z → k ≤ Fintype.card Z →
        2*ν*|(n:ℝ)-k| - ν*(|(n:ℝ)-m| + |(k:ℝ)-m|) ≤ centeredCost G m n k U) ∧
      (∀ n k, n ≤ Fintype.card Z → k ≤ Fintype.card Z →
        OneParticle m n k → ν ≤ centeredCost G m n k U) ∧
      (∀ n k l r, n ≤ Fintype.card Z → k ≤ Fintype.card Z →
        l ≤ Fintype.card Z → r ≤ Fintype.card Z →
        OneParticle m n k → OneParticle m l r → k+1 = n → l+1 = r →
        2*ν ≤ jointEnergy G n k U + jointEnergy G l r U - 2*groundEnergy G m U 0 0) := by
  have hb : 0 ≤ (4:ℝ)*d := by positivity
  obtain ⟨w,C,ν,ε,hn,he,h⟩ := Layout.layer_room p (maxIsland K) d (threshold_pos K) hb
  refine ⟨ν,ε,hn,he,?_⟩
  intro T Z R _ _ _ _ _ _ τ e g t m h₁ h₂ hw ht hm G
  have ha : ∀ {n k}, n ≤ Fintype.card Z → k ≤ Fintype.card Z →
      2*ν*|(n:ℝ)-k| - ν*(|(n:ℝ)-m| + |(k:ℝ)-m|) ≤ centeredCost G m n k U := fun {_ _} => (repeatAt K τ e).linear_cost h₁.all (h₁.cap h₂) hb (h₁.scale h₂ hw)
    (repeat_uniform K τ e) (repeat_size K τ e) hm hn (h t ht)
  have hy : ∀ {n k}, n ≤ Fintype.card Z → k ≤ Fintype.card Z → OneParticle m n k →
      ν ≤ centeredCost G m n k U := fun {_ _} => (repeatAt K τ e).one_cost h₁.all (h₁.cap h₂) hb (h₁.scale h₂ hw)
    (repeat_uniform K τ e) (repeat_size K τ e) hm hn (h t ht)
  refine ⟨fun _ _ => ha,fun _ _ => hy,?_⟩
  intro n k l r h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  have hu := hy h₃ h₄ h₇
  have hv := hy h₅ h₆ h₈
  subst n r
  simp only [centeredCost,Nat.cast_add,Nat.cast_one] at hu hv
  unfold G
  linarith only [hu,hv]

end Embed

end Exciton
