module

public import Exciton.HaloSeries
public import Exciton.Summability

/-! Integrating real edge variables on shortest torus paths. -/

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

def slope (t : Point N → ℝ) (e : Edge N) := t e.1 - t (tip e)

theorem span_le (h : Walk (grid (fun _ => 0)) n i j) : distance i j ≤ n := by
  simpa only [distance_same,zero_add] using
    h.lip (distance i) (fun e => distance_step i e.1 e.2)

theorem flip (i j : Point N) : distance i j = distance j i :=
  le_antisymm (span_le (shortest _ j i).rev) (span_le (shortest _ i j).rev)

theorem tri (i j o : Point N) : distance i o ≤ distance i j + distance j o :=
  span_le ((shortest _ i j).join (shortest _ j o))

theorem next_le (h : nextTo (grid (fun _ => 0)) i j) : distance i j ≤ 1 :=
  span_le (.step h (.stay 0 _))

structure Integral (i j : Point N) (p : (Edge N → ℝ) → ℝ) : Prop where
  add : ∀ A B, p (A+B) = p A + p B
  on_slope : ∀ t, p (slope t) = t j - t i
  step : ∀ e : Edge N, ∀ u : ℝ, p (Pi.single e u) = 0 ∨
    distance i e.1 ≤ distance i j ∧ distance e.1 j ≤ distance i j ∧
    distance (tip e) j ≤ distance i j ∧
    (p (Pi.single e u) = u ∨ p (Pi.single e u) = -u)

def uses (e : Edge N) (i o : Point N) :=
  (tip e = i ∧ e.1 = o) ∨ (e.1 = i ∧ tip e = o)

omit [Fintype ι] [∀ i, NeZero (N i)] in
theorem uses.next (h : uses e i o) : nextTo (grid (fun _ => 0)) i o := ⟨e,Or.symm h⟩

theorem Integral.advance (hp : Integral o j p) (he : uses e i o)
    (hd : distance i j = distance o j + 1) (a : ℝ → ℝ)
    (ha : ∀ x, a x = x ∨ a x = -x) (hz : a 0 = 0)
    (f : Edge N) (u : ℝ) :
    p (Pi.single f u) + a ((Pi.single f u : Edge N → ℝ) e) = 0 ∨
    distance i f.1 ≤ distance i j ∧ distance f.1 j ≤ distance i j ∧
    distance (tip f) j ≤ distance i j ∧
    (p (Pi.single f u) + a ((Pi.single f u : Edge N → ℝ) e) = u ∨
     p (Pi.single f u) + a ((Pi.single f u : Edge N → ℝ) e) = -u) := by
  have hl := next_le he.next
  by_cases hf : e = f
  · subst f
    have hh : p (Pi.single e u) = 0 := by
      rcases hp.step e u with hh|⟨_,h₁,h₂,_⟩
      · exact hh
      rcases he with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
    rw [hh,zero_add,Pi.single_eq_same]
    refine Or.inr ⟨?_,?_,?_,ha u⟩ <;> rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      (try simp only [distance_same]) <;> omega
  rw [Pi.single_eq_of_ne hf,hz,add_zero]
  rcases hp.step f u with hh|⟨h₁,h₂,h₃,h₄⟩
  · exact Or.inl hh
  exact Or.inr ⟨(tri i o f.1).trans (by omega),by omega,by omega,h₄⟩

end Trails

end Torus

end Exciton
