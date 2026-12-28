module

public import Exciton.FerryPower
public import Exciton.FerryWindow

/-! A volume-independent lower bound for the microscopic correlation on every bounded path with positive contact rates and port entries. -/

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

namespace Layout
variable (D : Layout T Z U)
variable {c : T}
variable {s : Finset T}
variable {M N : Mat (Fock Z)} {H H' : Mat D.Config}
variable {δ ϕ : ι → ℝ}
open Defect
variable {m k : ℕ} {ν η : ℝ}
variable {w x : ℝ} {V : ι → Mat (Fock Z)}
variable {K : ℕ}
variable {L p n : ℕ} {y : ℝ}

open Thermal
variable {u v τ : ℝ}
variable {C : ℝ}

theorem path_uniform (p K d n : ℕ) (hg : 0 < γ) (hb : 0 ≤ b)
    (hx : 0 < x) (hw : 0 < w) (hu : 0 < u) :
    ∃ B ε : ℝ, 0 < B ∧ 0 < ε ∧ ∀ {β t : ℝ}, B ≤ β → β*t^2 = x →
      ∀ {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
        [DecidableEq T] [DecidableEq ι] [DecidableEq Z] [Nonempty T]
        {U : ℝ} (D : Layout T Z U) {G : Links T ι} {g : Net Z R} {α : R → ι}
        {m : ℕ}, Routed D.label G g α → G.Degree d → Bound α g b →
        D.uniform γ → (∀ a, Fintype.card (D.piece a).X ≤ K) → D.margin m p →
        2*(p*K)*n ≤ Fintype.card T →
        ∀ (f e : D.Config) {a c : T} {s : Finset T} {k : ℕ},
        Route (D.lane f e G g α w) a c s k → k+1 ≤ n →
        D.concord G g α (incident G (insert a (insert c s))) →
        (e a).val = (f a).val+1 → (e c).val = (f c).val+1 →
        ∀ (i : (D.piece a).X) (j : (D.piece c).X), u ≤ (D.reading f e a c i j).re →
          ε ≤ (Exciton.G (D.assemble g t) m U β 0 ((D.piece a).p i) ((D.piece c).p j)).re := by
  obtain ⟨B,ε,hB,hε,h⟩ := route_window p K (d+n*d) n hg hb hx hw hu
  refine ⟨B,ε,hB,hε,?_⟩
  intro β t hβ ht T ι Z R _ _ _ _ _ _ _ _ U D G g α m hr hd hV hl hK hm hs f e a c s k
    hpath hk hcol h₁ h₂ i j hread
  obtain ⟨ha,hb',hc,hf,hj,hn,he⟩ := h β t hβ ht
  have hd' : G.Degree (d+n*d) := fun a => (hd a).trans (Nat.le_add_right ..)
  have q : D.Budget G α g m p K (d+n*d) γ b β t := ⟨hr,hd',hb,hV,hl,hK,ha,hb',hc,hm⟩
  have hi : (incident G (insert a (insert c s))).card ≤ 2*(d+n*d) := by
    have hv := Nat.mul_le_mul_right d (hpath.simple.2.2.2.le.trans hk)
    exact (incident_count hd _).trans (hv.trans (by omega))
  have hy := D.route_lower f e q hpath h₁ h₂ i j hw.le hk hs hf hcol hi hj hn
  rw [ht] at hy
  exact he.trans ((sub_le_sub (routeFloor_le p K (d+n*d) γ b hx hw hu hread (show k ≤ n by omega)) le_rfl).trans hy)

end Layout

end Embed

end Exciton
