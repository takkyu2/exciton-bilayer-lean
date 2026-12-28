module

public import Exciton.FiniteSample

/-! Physical endpoint matrix elements have a common positive lower bound across all copies of every mobile island. -/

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

namespace Layout
variable (D : Layout T Z U)

def baseSpin : D.Config := fun a => (D.piece a).lowerSpin

def firstSpin : D.Config := fun a => (D.piece a).nextSpin

def mobile (a : T) := (D.piece a).openBand

omit [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z] in
theorem first_step (ha : D.mobile a) : (D.firstSpin a).val = (D.baseSpin a).val+1 :=
  (D.piece a).raised ha

end Layout

variable (τ : T → κ) (E : Tiles K τ ≃ Z)
open Layout
variable {c : T} {s : Finset T}

omit [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z] in
theorem rate_port (ha : (repeatAt K τ E).mobile a)
    (x : (K (τ a)).X) :
    portRate K ≤ ((K (τ a)).responseAt x).re := by
  have hp : 0 < (K (τ a)).responseAt x :=
    port_strict _ _ ((K (τ a)).raised ha)
  exact least_le (v:=fun i : (Σ a, (K a).X) => ((K i.1).responseAt i.2).re)
    ⟨τ a,x⟩ (Complex.pos_iff.mp hp).1

omit [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z] in
theorem rate_ports (ha : (repeatAt K τ E).mobile a) (hc : (repeatAt K τ E).mobile c)
    (x : (K (τ a)).X) (y : (K (τ c)).X) :
    let D := repeatAt K τ E
    portRate K * portRate K ≤ (D.reading D.baseSpin D.firstSpin a c x y).re := by
  have hp : 0 < (K (τ a)).responseAt x := port_strict _ _ ((K (τ a)).raised ha)
  have hm := rate_port K τ E ha x
  change _ ≤ ((K (τ a)).responseAt x * conj ((K (τ c)).responseAt y)).re
  rw [Complex.mul_re,← (Complex.pos_iff.mp hp).2,zero_mul,sub_zero,Complex.conj_re]
  exact mul_le_mul hm (rate_port K τ E hc y) (portRate_pos _).le (Complex.pos_iff.mp hp).1.le

end Embed

end Exciton
