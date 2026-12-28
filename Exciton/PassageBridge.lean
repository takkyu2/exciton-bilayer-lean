module

public import Exciton.PassageEntries

/-! A finite crossing expansion. The cost is additive even if many channels join the same regions. -/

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

/-- A factorization at a single boundary clock. -/
def Across (s : Finset T) (d : ℕ) (M N : Mat (Fock Z)) :=
  Based D.label s M ∧ Priced D.label d M (Real.exp (2*d)) ∧
  Based D.label sᶜ N ∧ ‖N‖ ≤ 1 ∧ Commute (D.force sᶜ) N

/-- A zero-weight letter is permitted so that even the empty boundary has a nonempty clock list. -/
def CrossingSum (s : Finset T) (d : ℕ) (M : Mat (Fock Z)) (C : ℝ) :=
  ∃ (E : Type) (_ie : Fintype E) (_ : Nonempty E)
    (Y W : E → Mat (Fock Z)) (c : E → ℂ),
    (∀ i, D.Across s d (Y i) (W i)) ∧
    M = ∑ i, c i • (Y i * W i) ∧ (∑ i, ‖c i‖ * Real.exp (2*d)) ≤ C

variable {D}
theorem Across.single (h : D.Across s d M N) (z : ℂ)
    (hb : ‖z‖ * Real.exp (2*d) ≤ C) :
    D.CrossingSum s d (z • (M*N)) C := by
  refine ⟨Unit,inferInstance,inferInstance,fun _ => M,fun _ => N,fun _ => z,fun _ => h,?_,?_⟩
  · simp
  simpa using hb

theorem CrossingSum.add {c : ℝ} (hu : D.CrossingSum s d M C) (hv : D.CrossingSum s d N c) :
    D.CrossingSum s d (M+N) (C+c) := by
  obtain ⟨E,ie,he,Y,W,f,hY,rfl,hf⟩ := hu
  obtain ⟨E',ie',he',Y',W',f',hY',rfl,hf'⟩ := hv
  refine ⟨E ⊕ E',inferInstance,inferInstance,Sum.elim Y Y',Sum.elim W W',Sum.elim f f',?_,?_,?_⟩
  · rintro (i|i)
    · exact hY i
    exact hY' i
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  exact add_le_add hf hf'

theorem CrossingSum.sum {E : Type} (u : Finset E) {Y : E → Mat (Fock Z)} {c : E → ℝ}
    (hy : ∀ i ∈ u, D.CrossingSum s d (Y i) (c i)) :
    D.CrossingSum s d (∑ i ∈ u, Y i) (∑ i ∈ u, c i) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    have he : D.Across s d 1 1 := ⟨.one,Or.inl ⟨rfl,Real.one_le_exp (by positivity)⟩,
      .one,by simp,Commute.one_right _⟩
    simpa using he.single 0 (C:=0) (by simp)
  | @insert i u hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (hy i (mem_insert_self ..)).add (ih fun e he => hy e (mem_insert_of_mem he))

theorem CrossingSum.mono {c : ℝ} (h : D.CrossingSum s d M c) (hc : c ≤ C) :
    D.CrossingSum s d M C := by
  obtain ⟨E,ie,he,Y,W,f,hY,rfl,hf⟩ := h
  exact ⟨E,ie,he,Y,W,f,hY,rfl,hf.trans hc⟩

variable (D)
variable {a c : T}
theorem unit_across (ha : a ∈ s) (hc : c ∉ s) (i j : D.Spin a) (k l : D.Spin c) (d : ℕ) :
    D.Across s d (D.unit a i j) (D.unit c k l) :=
  ⟨D.unit_based (e:=id) ha i j,D.unit_price ..,D.unit_based (e:=id) (mem_compl.mpr hc) k l,
    D.one_norm ..,D.unit_force ..⟩

theorem unit_border (ha : (a ∈ s ∧ c ∉ s) ∨ (c ∈ s ∧ a ∉ s)) (i j : D.Spin a) (k l : D.Spin c)
    (z : ℂ) (hz : ‖z‖ * Real.exp (2*d) ≤ C) :
    D.CrossingSum s d (z • (D.unit a i j * D.unit c k l)) C := by
  rcases ha with ⟨ha,hc⟩|⟨hc,ha⟩
  · exact (D.unit_across ha hc i j k l d).single z hz
  have he : a ≠ c := fun h => ha (h.symm ▸ hc)
  rw [(D.unit_commute he i j k l).eq]
  exact (D.unit_across hc ha k l i j d).single z hz

end Embed.Layout

end Exciton
