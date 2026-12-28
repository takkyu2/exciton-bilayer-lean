module

public import Exciton.FrozenScale

/-! Uniform choices of the hop and temperature windows for any given path length and positive one-contact rates. -/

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

omit [Fintype T] in
theorem incident_count (hd : G.Degree d) (s : Finset T) : (incident G s).card ≤ s.card*d := by
  have hs : incident G s = s.biUnion G.starAt := by
    ext i
    simp only [in_incident,mem_biUnion,G.in_star]
  rw [hs]
  refine (card_biUnion_le ..).trans ((sum_le_sum fun i _ => hd i).trans ?_)
  rw [sum_const,smul_eq_mul]

def routeFloor (p K d n : ℕ) (γ b x w u : ℝ) :=
  (n.factorial:ℝ)⁻¹ * (min 1 (x*w))^n * u * patternFloor p K d γ b x n

theorem routeFloor_pos (p K d n : ℕ) (γ b : ℝ) (hx : 0 < x) (hw : 0 < w) (hu : 0 < u) :
    0 < routeFloor p K d n γ b x w u := by
  unfold routeFloor
  have := patternFloor_pos p K d γ b x n
  positivity

theorem routeFloor_le (p K d : ℕ) (γ b : ℝ) (hx : 0 < x) (hw : 0 < w) (hu : 0 < u)
    (hv : u ≤ v) (hn : k ≤ n) :
    routeFloor p K d n γ b x w u ≤
      (k.factorial:ℝ)⁻¹ * (x*w)^k * v * patternFloor p K d γ b x n := by
  have hf : (k.factorial:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hn
  have he : (min 1 (x*w))^n ≤ (x*w)^k := by
    exact (pow_le_pow_of_le_one (by positivity) (min_le_left ..) hn).trans
      (pow_le_pow_left₀ (by positivity) (min_le_right ..) _)
  have h := patternFloor_pos p K d γ b x n
  unfold routeFloor
  gcongr

theorem route_window (p K d n : ℕ) (hg : 0 < γ) (hb : 0 ≤ b)
    (hx : 0 < x) (hw : 0 < w) (hu : 0 < u) :
    ∃ B ε : ℝ, 0 < B ∧ 0 < ε ∧ ∀ β t : ℝ, B ≤ β → β*t^2 = x →
      0 < β ∧ |t| ≤ weakRadius p K γ (3*b) d ∧ winter p K γ ≤ β ∧
      affordable p K d γ b β t (n*(K+1)) ∧ |t| ≤ focusRadius d γ b ∧ t ≠ 0 ∧
      ε ≤ routeFloor p K d n γ b x w u - focusSlope p K d γ b x*|t| := by
  let L := focusSlope p K d γ b x
  let e := routeFloor p K d n γ b x w u / 2
  have he := half_pos (routeFloor_pos p K d n γ b hx hw hu)
  have hl : 0 < L := focusSlope_pos p K d hg hb x
  obtain ⟨B,hB,h⟩ := pattern_window p K d n hg hb hx
    (lt_min (focus_room d hg hb).1 (div_pos he hl))
  refine ⟨B,e,hB,he,?_⟩
  intro β t hβ ht
  obtain ⟨ha,hc,hd,hf,hs,hn⟩ := h β t hβ ht
  refine ⟨ha,hc,hd,hf,hs.trans (min_le_left ..),hn,?_⟩
  have hh := (le_div_iff₀ hl).mp (hs.trans (min_le_right ..))
  unfold L at hh
  unfold e
  linarith only [hh]

end Layout

end Embed

end Exciton
