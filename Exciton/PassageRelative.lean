module

public import Exciton.PassageLocal
public import Exciton.BackdropGain

/-! Putting back the low-band projections on the marked islands at fixed exchange. -/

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
variable {k : ℕ}

omit [Fintype T] in
theorem idle_relative (hM : M.IsHermitian) (hk : ∀ a, Fintype.card (D.piece a).X ≤ k)
    (hd : Disjoint r s) (hi : D.Idle s M) :
    massOf (D.force r) M ≤ ((4:ℝ)^k)^s.card * massOf (D.force (r ∪ s)) M := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨hd₁, hd₂⟩ := disjoint_insert_right.mp hd
    have hu : a ∉ r ∪ s := by simp [hd₁,ha]
    refine (ih hd₂ fun c hc => hi c (mem_insert_of_mem hc)).trans ?_
    rw [union_insert,card_insert_of_notMem ha,pow_succ,mul_assoc,D.force_insert hu]
    exact mul_le_mul_of_nonneg_left
      (D.idle_mass (hi a (mem_insert_self ..)) hu (hk a) hM) (by positivity)

def exchangeWeight (G : Links T ι) (V : ι → Mat (Fock Z)) (x : ℝ) :=
  D.background univ (D.gain G V x univ)

theorem exterior_le (hr : Routed D.label G g α) (θ : R → ℝ) (hx : 0 ≤ x)
    (hk : ∀ a, Fintype.card (D.piece a).X ≤ k) (s : Finset T) :
    D.exteriorExchange G (bundle α g θ) s x ≤
      ((4:ℝ)^k)^s.card * D.exchangeWeight G (bundle α g θ) x := by
  have hd : Disjoint (within G sᶜ) (incident G s) := by
    rw [← far_set]
    exact disjoint_compl_left
  have hm := D.gain_adj G (bundle_adj α g θ) x (within G sᶜ)
  have hh := D.idle_relative hm hk disjoint_compl_left (D.gain_idle hr θ x hd)
  rw [show sᶜ ∪ s = univ by ext a; simp] at hh
  rw [exteriorExchange,exchangeWeight,background,background,← mul_div_assoc,
    Matrix.trace_mul_comm (D.force sᶜ),Matrix.trace_mul_comm (D.force univ)]
  refine div_le_div_of_nonneg_right (hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    (Nat.cast_nonneg _)
  exact Defect.mass_le (D.force_cut univ) hm
    (D.force_comm fun a _ => (D.gain_comm hr θ _ _ a).symm)
    (D.force_comm fun a _ => (D.gain_comm hr θ _ _ a).symm)
    (compress_le (D.force_cut _) (D.gain_subset G (bundle_adj α g θ) hx (subset_univ _)))

end Embed.Layout

end Exciton
