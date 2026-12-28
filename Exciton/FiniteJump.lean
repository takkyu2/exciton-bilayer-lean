module

public import Exciton.FinitePorts

/-! Uniform microscopic exchange coefficient on every aligned contact of two mobile islands from a fixed finite library. -/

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
variable {κ Y : Type} [Fintype κ] (K : κ → Island Y U) {n p m : ℕ} {x w u : ℝ}

variable (τ : T → κ) (E : Tiles K τ ≃ Z)
open Layout
variable {c : T} {s : Finset T}

omit [Fintype T] [Fintype ι] [Fintype Z] in
theorem rate_jump (hr : Routed (repeatAt K τ E).label G g α)
    (hd : Cap (repeatAt K τ E).label g d) (hw : ∀ r, g.amp r = 1)
    (hi : α r = i) (hu : (repeatAt K τ E).matched G g α i u)
    (hl : (repeatAt K τ E).mobile (G.l i))
    (hc : (repeatAt K τ E).mobile (G.r i)) :
    let D := repeatAt K τ E
    jumpRate K d ≤ (D.fareAt D.baseSpin D.firstSpin G g α i u).re := by
  let D := repeatAt K τ E
  have hn : D.contactMatrix G g α i ≠ 0 :=
    (D.covered hr i).nonzero (fun r => by rw [hw]; exact one_pos) hi
  have hh := D.fareAt_pos D.baseSpin D.firstSpin u hn (D.first_step hl) (D.first_step hc)
  have he : D.fareAt D.baseSpin D.firstSpin G g α i u =
      (K (τ (G.l i))).jumpAt (K (τ (G.r i))) (D.contactMatrix G g α i) u := by
    simp only [fareAt,spinMatrix,phasedLaw,Virtual.phase,Complex.ofReal_zero,zero_mul,
      Complex.exp_zero,inv_one,one_pow,sub_self,zero_smul,add_zero]
    rfl
  change jumpRate K d ≤ (D.fareAt D.baseSpin D.firstSpin G g α i u).re
  rw [he] at hh ⊢
  exact sample_lower K _ _ _ u hu.1
    (integral_entries hr hd hw i (D.p₁ G i) (D.p₂ G i)) (Complex.pos_iff.mp hh).1

def Layout.neighbors (D : Layout T Z U) (g : Net Z R) (a c : T) :=
  D.mobile a ∧ D.mobile c ∧ ∃ r, endpointSet D.label g r = {a,c}

omit [Fintype ι] in
theorem rate_lane (hr : Routed (repeatAt K τ E).label G g α)
    (hd : Cap (repeatAt K τ E).label g d) (hw : ∀ r, g.amp r = 1)
    (hcol : ∀ i, ∃ u, (repeatAt K τ E).matched G g α i u)
    (h : (repeatAt K τ E).neighbors g a c) :
    let D := repeatAt K τ E
    D.lane D.baseSpin D.firstSpin G g α (jumpRate K d) a c := by
  let D := repeatAt K τ E
  obtain ⟨ha,hc,r,he⟩ := h
  obtain ⟨u,hu⟩ := hcol (α r)
  have hx : G.ends (α r) = {a,c} := (hr r).trans he
  have hn (z) (hz : z ∈ G.ends (α r)) : D.mobile z := by
    rw [hx,mem_insert,mem_singleton] at hz
    exact hz.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hc)
  exact D.local_lane D.baseSpin D.firstSpin hr hu (jumpRate_pos _ _).le
    (rate_jump K τ E hr hd hw rfl hu (hn _ (by simp [Links.ends])) (hn _ (by simp [Links.ends]))) hx

end Embed

end Exciton
