module

public import Exciton.FrozenOriginal

/-! Choosing a volume-independent positive temperature scale for the full canonical lower bound. -/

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

def patternTemp (p K d : ℕ) (γ b x : ℝ) (n : ℕ) :=
  floorCost p K d γ b x / (γ/2*budgetFloor p K d γ b x (n*(K+1)))

theorem pattern_ready (hg : 0 < γ) (hx : β*t^2 = x)
    (ht : patternTemp p K d γ b x n ≤ β) :
    affordable p K d γ b β t (n*(K+1)) := by
  unfold affordable
  rw [hx,mul_assoc]
  exact (div_le_iff₀ (mul_pos (half_pos hg) (floor_pos ..))).mp ht

theorem pattern_window (p K d n : ℕ) (hg : 0 < γ) (hb : 0 ≤ b)
    (hx : 0 < x) (hu : 0 < u) :
    ∃ B : ℝ, 0 < B ∧ ∀ β t : ℝ, B ≤ β → β*t^2 = x →
      0 < β ∧ |t| ≤ weakRadius p K γ (3*b) d ∧ winter p K γ ≤ β ∧
      affordable p K d γ b β t (n*(K+1)) ∧ |t| ≤ u ∧ t ≠ 0 := by
  let r := min (weakRadius p K γ (3*b) d) u
  have hr : 0 < r := lt_min (weakRadius_pos p K hg (by positivity) d) hu
  let B := max (x/r^2) (max (winter p K γ) (patternTemp p K d γ b x n))
  have hB : 0 < B := lt_of_lt_of_le (by positivity : 0 < x/r^2) (le_max_left _ _)
  refine ⟨B,hB,?_⟩
  intro β t h ht
  have hh := hB.trans_le h
  obtain ⟨hl,hw,hp⟩ := (show x/r^2 ≤ β ∧ winter p K γ ≤ β ∧ patternTemp p K d γ b x n ≤ β from
    by simpa only [B,max_le_iff] using h)
  have hs : t^2 ≤ r^2 := le_of_mul_le_mul_left (ht.le.trans ((div_le_iff₀ (by positivity)).mp hl)) hh
  have he : |t| ≤ r := by nlinarith [sq_abs t]
  have hn : t ≠ 0 := by rintro rfl; simp at ht; linarith
  exact ⟨hh,he.trans (min_le_left ..),hw,pattern_ready hg ht hp,he.trans (min_le_right ..),hn⟩

theorem pattern_uniform (p K d n : ℕ) (hg : 0 < γ) (hb : 0 ≤ b)
    (hx : 0 < x) :
    ∃ B ε : ℝ, 0 < B ∧ 0 < ε ∧ ∀ {β t : ℝ}, B ≤ β → β*t^2 = x →
      ∀ {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
        [DecidableEq T] [DecidableEq ι] [DecidableEq Z] [Nonempty T]
        {U : ℝ} (D : Layout T Z U) {G : Links T ι} {g : Net Z R} {α : R → ι}
        {m : ℕ} {s : Finset T}, Routed D.label G g α → G.Degree d → Bound α g b →
        D.uniform γ → (∀ a, Fintype.card (D.piece a).X ≤ K) → D.margin m p →
        s.card ≤ n → 2*(p*K)*n ≤ Fintype.card T → ∀ u : D.Config,
        ε * D.packet α g 0 m β t ≤ massOf (partAt m (D.units s u u)) (D.thermal (bundle α g 0) β t) := by
  obtain ⟨B,hB,h⟩ := pattern_window p K d n hg hb hx one_pos
  refine ⟨B,patternFloor p K d γ b x n,hB,patternFloor_pos _ _ _ _ _ _ _,?_⟩
  intro β t hβ ht T ι Z R _ _ _ _ _ _ _ _ U D G g α m s hr hd hw hl hK hm hn hs u
  obtain ⟨he,hs',hc,ha,_⟩ := h β t hβ ht
  have q : D.Budget G α g m p K d γ b β t := ⟨hr,hd,hb,hw,hl,hK,he,hs',hc,hm⟩
  rw [← ht]
  exact q.local_pattern hn hs ha u

end Layout

end Embed

end Exciton
