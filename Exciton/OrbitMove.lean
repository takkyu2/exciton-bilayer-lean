module

public import Exciton.SymmetryPole
public import Exciton.Share

/-! A bounded walk transfers the two-site seed in the zero-temperature canonical state. -/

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

variable {N : Mat (Fixed X (m+1))} {P' : Mat (Fixed X (m+2))}

variable {ρ : ℝ}

open Filter Topology
variable {d k : ℕ} {t v : ℝ}

def transported (ρ U t v : ℝ) (d k : ℕ) :=
  (ρ^2/3 / (localFactor 1 U t v d)^2) ^ (16^(k+k))

theorem transported_pos (hp : 0 < ρ) (hu : 0 < U) (ht : 0 ≤ t)
    (v : ℝ) (d k : ℕ) : 0 < transported ρ U t v d k := by
  have ha : 0 < localFactor 1 U t v d := lt_of_lt_of_le zero_lt_one
    (localFactor_ge one_pos hu ht _ _)
  unfold transported
  positivity

theorem ground_move (h : Connected g U) (hm : m ≤ Fintype.card X)
    (hd : Sparse g univ d) (ht : 0 ≤ t) (hw : ∀ i, |g.amp i| ≤ t)
    (hv : 0 < v) (hh : ∀ i, v ≤ g.amp i)
    {u w : X} (hu : u ≠ w)
    (h₁ : Walk g k x u) (h₂ : Walk g k y w)
    (hc : ρ^2 / 3 ≤ (groundG g m U u w).re) :
    transported ρ U t v d k ≤ (groundG g m U x y).re := by
  let C := localFactor 1 U t v d
  have hC : 1 ≤ C := localFactor_ge one_pos h.repels ht v d
  have hC' : 1 ≤ C^2 := one_le_pow₀ hC
  have hC'' : 0 < C^2 := by linarith
  have H (x y) : Tendsto (fun β => Spread.share g m U β C x y)
      atTop (𝓝 ((groundG g m U x y).re / C^2)) :=
    ((Complex.continuous_re.tendsto _).comp (G_limit g hm U x y)).div_const _
  refine (pow_le_pow_left₀ (by positivity : 0 ≤ ρ^2/3/C^2)
    (div_le_div_of_nonneg_right hc hC''.le) (16^(k+k))).trans ?_
  have he := le_of_tendsto_of_tendsto ((H u w).pow (16^(k+k))) (H x y)
    ((eventually_ge_atTop (1:ℝ)).mono fun β hb =>
      (physical_transport h.proper hm hd hw ht hv hh h.repels one_pos hb).pair hu h₁ h₂)
  exact he.trans (div_le_self (ground_sign h.proper hm h.repels.le x y) hC')

end Magnet

end Exciton
