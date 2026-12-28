module

public import Exciton.ColorLocal
public import Exciton.ChargeFamily

/-! Uniform lower bound for physical correlators through mobile islands with equal weak amplitudes. -/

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

omit [Fintype T] in
theorem Layout.Route.map {r r' : T → T → Prop} (h : Route r a c s n)
    (hw : ∀ a c, r a c → r' a c) : Route r' a c s n := by
  induction h with
  | direct he hn => exact .direct (hw _ _ he) hn
  | extend h he hc ih => exact .extend ih (hw _ _ he) hc

omit [Fintype T] [Fintype R] [Fintype Z] [DecidableEq Z] in
theorem Layout.Route.both {D : Layout T Z U} (h : Route (D.neighbors g) a c s n) :
    D.mobile a ∧ D.mobile c := by
  induction h with
  | direct he hn => exact ⟨he.1,he.2.1⟩
  | extend h he hc ih => exact ⟨ih.1,he.2.1⟩

theorem library_path (p d n : ℕ) (hx : 0 < x) :
    ∃ B ε : ℝ, 0 < B ∧ 0 < ε ∧ ∀ {β t : ℝ}, B ≤ β → β*t^2 = x →
    ∀ {T Z R : Type} [Fintype T] [Fintype Z] [Fintype R] [Nonempty T]
      [DecidableEq T] [DecidableEq Z]
      (τ : T → κ) (E : Tiles K τ ≃ Z) (g : Net Z R) (m : ℕ),
      let D := repeatAt K τ E
      Crossing D.label g → Cap D.label g d → (∀ r, g.amp r = 1) →
      (∃ χ, Checked (D.assemble g t) χ) →
      D.margin m p → 2*(p*maxIsland K)*n ≤ Fintype.card T →
      ∀ {a c : T} {s : Finset T} {k : ℕ}, Route (D.neighbors g) a c s k → k+1 ≤ n →
      ∀ i j : Z, D.label i = a → D.label j = c →
      ε ≤ (Exciton.G (D.assemble g t) m U β 0 i j).re := by
  have hb : 0 ≤ (4:ℝ)*d := by positivity
  obtain ⟨B,ε,hB,hε,h⟩ := path_uniform p (maxIsland K) d n (threshold_pos K) hb hx
    (jumpRate_pos K d) (mul_pos (portRate_pos K) (portRate_pos K))
  refine ⟨B,ε,hB,hε,?_⟩
  intro β t hβ ht T Z R _ _ _ _ _ _ τ E g m D hr hd hw hcolor hm hs a c s k hp hk i j hi hj
  obtain ⟨χ,hχ⟩ := hcolor
  obtain ⟨i,rfl⟩ := (D.range a i).mpr hi
  obtain ⟨j,rfl⟩ := (D.range c j).mpr hj
  have hg := D.match_color hχ hr.graph (group D.label g)
  have hh := hp.map (r':=D.lane D.baseSpin D.firstSpin hr.graph g (group D.label g) (jumpRate K d))
    (fun _ _ => rate_lane K τ E hr.all hd hw hg)
  exact h hβ ht D hr.all (hr.cap hd) (hr.scale hd (fun r => by rw [hw,abs_one]))
    (repeat_uniform K τ E) (repeat_size K τ E) hm hs D.baseSpin D.firstSpin hh hk
    (fun i _ => hg i) (D.first_step hp.both.1) (D.first_step hp.both.2) i j
    (rate_ports K τ E hp.both.1 hp.both.2 i j)

end Embed

end Exciton
