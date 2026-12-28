module

public import Exciton.EncloseTrace

/-! Bounded physical insertions can be split across any chosen boundary. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed.Layout

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β x ε C ρ : ℝ}
    {G : Links T ι} {g : Net Z R} {α : R → ι} {θ : R → ℝ} {δ ϕ : ι → ℝ}
    {V : ι → Mat (Fock Z)} {s r : Finset T} {F I J B : Finset ι}
    {M N : Mat (Fock Z)} {R₀ : ℝ}
variable (D : Layout T Z U)

open Defect Coupled
variable {m k p : ℕ} {ν u : ℝ} {A : Mat (Fock Z)}

def DividesAcross (s : Finset T) (W : Mat (Fock Z)) :=
  ∃ N A, Based D.label s N ∧ Based D.label sᶜ A ∧ ‖N‖ ≤ 1 ∧ ‖A‖ ≤ 1 ∧ W = N*A

theorem DividesAcross.identity (s : Finset T) : D.DividesAcross s 1 :=
  ⟨1,1,.one,.one,by simp,by simp,by simp⟩

theorem DividesAcross.times {D : Layout T Z U} (hM : D.DividesAcross s M)
    (hN : D.DividesAcross s N) : D.DividesAcross s (M*N) := by
  obtain ⟨B,C,hb,hc,h₁,h₂,rfl⟩ := hM
  obtain ⟨P,Q,hp,hq,h₃,h₄,rfl⟩ := hN
  refine ⟨B*P,C*Q,hb.times hp,hc.times hq,
    (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) h₃).trans h₁),
    (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) h₄).trans h₂),?_⟩
  rw [← Matrix.mul_assoc,Matrix.mul_assoc B,(hc.commute hp disjoint_compl_left).eq,
    ← Matrix.mul_assoc,Matrix.mul_assoc (B*P)]

theorem ferry_divides (s : Finset T) (z : Z) (b : Bool) : D.DividesAcross s (ferry z b) := by
  by_cases h : D.label z ∈ s
  · exact ⟨_,1,Based.pair h _,.one,ferry_norm z b,by simp,by simp⟩
  exact ⟨1,_,.one,Based.pair (mem_compl.mpr h) _,by simp,ferry_norm z b,by simp⟩

theorem observe_divides (s : Finset T) (z w : Z) : D.DividesAcross s (observe z w) :=
  (D.ferry_divides s z true).times (D.ferry_divides s w false)

theorem coefficient_bound [Nonempty T] (hr : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ)
    (hG : G.Degree d) (hg : D.uniform γ) (hb : 0 ≤ b) (hv : Bound α g b)
    (hβ : 0 ≤ β) (he : 0 < ε) (hx : β*t^2 ≤ x)
    (ht : |t| ≤ allowedDew d γ b x (fixedAccuracy p k d b γ x ε))
    (hr' : Real.exp (-(β*γ)) ≤ fixedAccuracy p k d b γ x ε)
    (hk : ∀ a, Fintype.card (D.piece a).X ≤ k) (hm : D.margin m p)
    (hn : D.DividesAcross (footprint G F ∪ r) N) :
    ‖D.coefficient G (bundle α g θ) β t m N F r‖ ≤
      ε^(F.card+r.card) * (3 * D.spinZ m (D.network G g α δ ϕ) (β*t^2)) := by
  obtain ⟨P,Q,hp,hq,h₁,h₂,rfl⟩ := hn
  rw [coefficient,norm_mul,Complex.norm_natCast]
  have hj := D.spinZ_ge hr hθ m (β*t^2)
  have hh := D.fixed_marks hr hθ hG hg hb hv hβ he hx ht hr' hk hm hp hq h₂
  rw [sectorWeight,← mul_div_assoc,← mul_div_assoc] at hh
  rw [mul_comm]
  refine (le_div_iff₀ (by positivity : (0:ℝ) < Fintype.card (Fock Z))).mp (hh.trans ?_)
  gcongr
  exact mul_le_of_le_one_right (by positivity) h₁

end Embed.Layout

end Exciton
