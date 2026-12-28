module

public import Exciton.FrozenWalk
public import Exciton.FrozenChoice

/-! Any spin level on one additional isolated island has a size-independent conditional mass. -/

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

variable {Q : Mat (Fock Z)}

namespace Budget
variable {D}
variable (q : D.Budget G α g m p K d γ b β t)
include q

theorem level_next [Nonempty T] (h : D.Held (D.thermal (bundle α g 0) β t) Q s)
    (ha : a ∉ s) (ht : D.still (D.thermal (bundle α g 0) β t) a)
    (hs : 2*(p*K)*(insert a s).card ≤ Fintype.card T)
    (hc : affordable p K d γ b β t n)
    (i j : D.Spin a) (hi : k+i.val = m+j.val) (hk : m = k+1 ∨ k = m+1)
    (he : D.ample g α m p K d γ b β t (Q * D.unit a j j) n) :
    D.ample g α m p K d γ b β t (Q * D.unit a i i) (n+1) := by
  have hp : 0 ≤ D.packet α g 0 m β t :=
    mass_ge (section_cut ..) (D.thermal_adj (bundle_adj α g 0) _ _)
  have hβ := q.temp
  have hf := floor_pos p K d γ b (β*t^2) n
  have hu : 2*(2*((p:ℝ)*K))*(reserveCost K d γ b (β*t^2) / budgetFloor p K d γ b (β*t^2) n) ≤
      β*(γ/2) := by
    rw [← mul_div_assoc,div_le_iff₀ hf]
    exact le_trans (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (by norm_num) (ceiling_pos p K d γ b).le)
        (by positivity))) hc
  have hh := q.held_step (h.extend ha ht j) hs hk hf hu he
  rw [h.shift ha ht i j hi] at hh
  exact (mul_le_mul_of_nonneg_right (quota_move ..) hp).trans hh

theorem force_level [Nonempty T] (h : D.Held (D.thermal (bundle α g 0) β t) Q s)
    (ha : a ∉ s) (ht : D.still (D.thermal (bundle α g 0) β t) a)
    (hs : 2*(p*K)*(insert a s).card ≤ Fintype.card T)
    (hc : affordable p K d γ b β t (n+1+K))
    (he : D.ample g α m p K d γ b β t Q n) (i : D.Spin a) :
    D.ample g α m p K d γ b β t (Q * D.unit a i i) (n+1+K) := by
  obtain ⟨j,hj⟩ := q.choose_level h (hc.mono q.temp q.gap.1 (by omega)) he a
  have hi := (band_size i).trans (q.size a)
  have hv := (band_size j).trans (q.size a)
  refine D.band_walk (n:=n+1) (k:=K) a
    (fun r l => D.ample g α m p K d γ b β t (Q * D.unit a r r) l) i j (by omega)
    (by omega) hj ?_
  intro v u l hl h₁ h₂ hex
  have hx := hc.mono q.temp q.gap.1 hl.le
  rcases lt_trichotomy v.val u.val with hh | hh | hh
  · have hm := D.margin_positive q.inside
    exact q.level_next h ha ht hs hx u v (k:=m-1) (by omega) (by omega) hex
  · have hh' : v = u := Subtype.ext hh
    subst u
    exact D.ample_later hex q.temp q.gap.1 (by omega)
  exact q.level_next h ha ht hs hx u v (k:=m+1) (by omega) (by omega) hex

end Budget
end Layout

end Embed

end Exciton
