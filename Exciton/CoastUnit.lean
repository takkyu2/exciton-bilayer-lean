module

public import Exciton.CoastWiring

/-! A spin transition on one island changes just the register read by that island. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed.Layout

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β x ε C ρ : ℝ}
    {G : Links T ι} {g : Net Z R} {α : R → ι} {θ : R → ℝ} {δ ϕ : ι → ℝ}
    {V : ι → Mat (Fock Z)} {s r : Finset T} {F I J B : Finset ι}
    {M N : Mat (Fock Z)} {R₀ : ℝ}
variable (D : Layout T Z U)
open Desk Filter Topology Partitioned Clockwork Coupled
open scoped Kronecker
variable {O E : Type} [Fintype O] [DecidableEq O] {X : O → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]
    [Fintype E] [DecidableEq E] {n : ℕ} {l : List E} {Q : Finset O}
    {J₁ L : Mat (Fock Z × Word X)} {P W : ∀ i, Mat (X i)}
    {A : E → ∀ i, Mat (X i)}
variable {e : Word X ≃ D.Config} {f : T → O} {a c : T}

variable {D}

omit [Fintype Z] [DecidableEq Z] in
theorem Wired.local_unit (h : D.Wired e f) (a : T) (i j : D.Spin a) :
    ∃ M : Mat (X (f a)), Desk.pull e (D.nextSpin a i j) = Desk.insertAt X (f a) M := by
  classical
  let σ : Word X := Classical.choice inferInstance
  let lift (x : X (f a)) := Function.update σ (f a) x
  let H (u v : Word X) := j = e v a ∧ i = e u a ∧
    ∀ b, f b = f a → b ≠ a → e v b = e u b
  let M : Mat (X (f a)) := Matrix.of fun x y => if H (lift x) (lift y) then 1 else 0
  refine ⟨M,?_⟩
  have hh (v : Word X) (b) (hb : f b = f a) :
      e (lift (v (f a))) b = e v b := by
    apply h b
    have hg (c : O) (hc : c = f a) : lift (v (f a)) c = v c := by
      subst c; simp [lift]
    exact hg _ hb
  ext u v
  have hc : Desk.Except (f a) u v ↔ Desk.Except (f a) v u :=
    ⟨fun h b hb => (h b hb).symm,fun h b hb => (h b hb).symm⟩
  have he : H (lift (u (f a))) (lift (v (f a))) ↔ H u v := by
    unfold H
    rw [hh _ a rfl,hh _ a rfl]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    exact forall_congr' fun b => forall_congr' fun hb => by rw [hh _ b hb,hh _ b hb]
  rw [Desk.pull_apply,Desk.insert_apply,nextSpin,Matrix.of_apply]
  dsimp only [M,Matrix.of_apply]
  rw [← ite_and]
  refine if_congr ?_ rfl rfl
  rw [D.put_iff,h.except,hc,he]
  unfold H
  tauto

theorem Wired.based (h : D.Wired e f) (ha : f a ∈ Q) (s : Finset T) (i j : D.Spin a) :
    Tied D.label s X Q (outerCopy (Fock Z) (Desk.pull e (D.nextSpin a i j))) := by
  obtain ⟨M,hm⟩ := h.local_unit a i j
  rw [hm]
  exact .single ha M

end Embed.Layout

end Exciton
