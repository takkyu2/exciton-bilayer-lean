module

public import Exciton.CoastEmpty

/-! A change of basis whose individual coordinates each read a single register. -/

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

def Wired (e : Word X ≃ D.Config) (f : T → O) :=
  ∀ (a : T) (u v : Word X), u (f a) = v (f a) → e u a = e v a

omit [Fintype T] [Fintype Z] [DecidableEq Z] [Fintype O] [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)] in
theorem put_iff (a : T) (i : D.Spin a) (u v : D.Config) :
    D.put v a i = u ↔ i = u a ∧ Desk.Except a v u := by
  constructor
  · rintro rfl
    exact ⟨by simp [put],fun b hb => by simp [put,hb]⟩
  rintro ⟨ha,hk⟩
  funext b
  by_cases he : b = a
  · subst b; simp [put,ha]
  simp [put,he,hk b he]

variable {D}
omit [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z] [Fintype O]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)] in
theorem Wired.spectators (h : D.Wired e f) (i : O) (u v : Word X) :
    (∀ b, f b ≠ i → e u b = e v b) ↔ Desk.Except i u v := by
  refine ⟨fun ht => ?_,fun hu b hb => h b u v (hu (f b) hb)⟩
  have he : Function.update u i (v i) = v := by
    apply e.injective
    funext b
    by_cases hb : f b = i
    · subst i
      exact h b (Function.update u (f b) (v (f b))) v (by simp)
    exact (h b (Function.update u i (v i)) u (by simp [hb])).trans (ht b hb)
  intro a ha
  simpa [ha] using congrFun he a

omit [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z] [Fintype O]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)] in
theorem Wired.except (h : D.Wired e f) (a : T) (u v : Word X) :
    Desk.Except a (e u) (e v) ↔ Desk.Except (f a) u v ∧
      ∀ b, f b = f a → b ≠ a → e u b = e v b := by
  constructor
  · intro hk
    exact ⟨(h.spectators _ _ _).mp (fun b hb => hk b (fun e => hb (congrArg f e))),
      fun b _ hb => hk b hb⟩
  rintro ⟨hk,ht⟩ b hb
  by_cases he : f b = f a
  · exact ht b he hb
  exact (h.spectators _ _ _).mpr hk b he

end Embed.Layout

end Exciton
