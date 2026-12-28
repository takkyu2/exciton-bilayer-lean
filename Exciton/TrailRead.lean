module

public import Exciton.Trail

/-! Shortest paths never use a directed bond twice. -/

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

theorem exists_integral (i j : Point N) : ∃ p, Integral i j p := by
  have hh (k : ℕ) (i : Point N) (ht : Walk (grid (fun _ => 0)) k i j)
      (hd : distance i j = k) : ∃ p, Integral i j p := by
    induction ht with
    | stay => exact ⟨fun _ => 0,fun A B => by simp,fun t => (sub_self _).symm,fun e u => .inl rfl⟩
    | @step k i o j h₁ h₂ ih =>
      have ho : distance o j = k := by
        have ha := span_le h₂
        have hb := next_le h₁
        have hc := tri i o j
        omega
      obtain ⟨p,hp⟩ := ih ho
      obtain ⟨e,he⟩ := h₁
      have hu : uses e i o := he.symm
      have hw : distance i j = distance o j + 1 := by omega
      rcases he.symm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · refine ⟨fun A => p A + A e,?_,?_,
          hp.advance hu hw id (fun _ => .inl rfl) rfl⟩
        · intro A B; rw [hp.add,Pi.add_apply]; ring
        intro t; rw [hp.on_slope,slope]; simp only [grid]; ring
      refine ⟨fun A => p A + -A e,?_,?_,
        hp.advance hu hw Neg.neg (fun _ => .inr rfl) neg_zero⟩
      · intro A B; rw [hp.add,Pi.add_apply]; ring
      intro t; rw [hp.on_slope,slope]; simp only [grid]; ring
  exact hh _ i (shortest _ i j) rfl

def read (i j : Point N) := Classical.choose (exists_integral i j)

theorem read_integral (i j : Point N) : Integral i j (read i j) :=
  Classical.choose_spec (exists_integral i j)

def chart (i : Point N) (k : ℕ) (A : Edge N → ℝ) (j : Point N) :=
  if distance i j ≤ k+1 then read i j A else 0

theorem chart_add (i : Point N) (k : ℕ) (A B : Edge N → ℝ) :
    chart i k (A+B) = chart i k A + chart i k B := by
  funext j
  by_cases hj : distance i j ≤ k+1 <;> simp [chart,hj,(read_integral i j).add]

theorem chart_step (i : Point N) (k : ℕ) (e : Edge N) (u : ℝ) (j : Point N) :
    chart i k (Pi.single e u) j = 0 ∨
    distance i j ≤ k+1 ∧ distance i e.1 ≤ k+1 ∧
      (chart i k (Pi.single e u) j = u ∨ chart i k (Pi.single e u) j = -u) := by
  rw [chart]
  split
  next hj =>
    rcases (read_integral i j).step e u with h|⟨ha,_,_,hb⟩
    · exact Or.inl h
    exact Or.inr ⟨hj,ha.trans hj,hb⟩
  exact Or.inl rfl

end Trails

end Torus

end Exciton
