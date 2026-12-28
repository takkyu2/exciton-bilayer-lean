module

public import Exciton.PassageRegion
public import Exciton.PassageSplit

/-! Expand only crossings of a prescribed boundary. The exterior evolution remains exact. -/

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
open Clockwork Coupled Passage Filter Topology
variable {E : Type} [Fintype E] [DecidableEq E] {L : List E}
    {Y W : E → Mat (Fock Z)} {c : E → ℂ} {K A : Mat (Fock Z)} {n : ℕ}
    {p q : E → ℝ}

/-- The factor made from the marked region for a given boundary history. -/
def innerRun (G : Links T ι) (V : ι → Mat (Fock Z)) (β t : ℝ)
    (s : Finset T) (F : Finset ι) (r : Finset T) (M N : Mat (Fock Z))
    (L : List E) (Y : E → Mat (Fock Z)) (S : Finset (Beats E n)) :=
  D.localChain G V β t s F r M N (rounds L n) (fun _ => stride E n) (recorded S Y)

def excursions (G : Links T ι) (V : ι → Mat (Fock Z)) (β t : ℝ)
    (s : Finset T) (F : Finset ι) (r : Finset T) (M N K A : Mat (Fock Z))
    (L : List E) (Y W : E → Mat (Fock Z)) (c : E → ℂ) (n : ℕ) :=
  ∑ S : Finset (Beats E n), Clockwork.bill c S *
    (D.innerRun G V β t s F r M N L Y S * side L S W K (A * D.force sᶜ))

omit [Fintype ι] in
theorem excursions_eq (G : Links T ι) (V : ι → Mat (Fock Z)) (β t : ℝ)
    (s : Finset T) (F : Finset ι) (r : Finset T) (M N K A : Mat (Fock Z))
    (L : List E) (Y W : E → Mat (Fock Z)) (c : E → ℂ) (n : ℕ) :
    D.excursions G V β t s F r M N K A L Y W c n =
      Expansion.mixed (fun I => ∑ S : Finset (Beats E n), Clockwork.bill c S *
        (side L S Y (D.contactCore G V F I β t + M) (N * D.residueAt β (s \ footprint G F) r) *
          side L S W K (A * D.force sᶜ))) F := by
  simp only [excursions,innerRun,localChain,Expansion.mixed,side,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun S _ => by ring

omit [Fintype ι] in
theorem excursions_limit [Nonempty E] (hr : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ)
    (hs : footprint G F ⊆ s) (hR : r ⊆ s)
    (hm : Based D.label s M) (hn : Based D.label s N)
    (hk : Based D.label sᶜ K) (ha : Based D.label sᶜ A)
    (hy : ∀ i, Based D.label s (Y i)) (hw : ∀ i, Based D.label sᶜ (W i))
    (hL : Whole L) (c : E → ℂ) (β t : ℝ) :
    Tendsto (D.excursions G (bundle α g θ) β t s F r M N K A L Y W c) atTop
      (𝓝 (D.markedSample G (bundle α g θ) β t F r
        (M + K + ∑ i, c i • (Y i * W i)) (N*A))) := by
  refine Tendsto.congr' (Eventually.of_forall fun n => D.excursions_eq G _ β t s F r M N K A L Y W c n |>.symm) ?_
  unfold markedSample Expansion.mixed
  refine tendsto_finsetSum _ fun I hi => Tendsto.const_mul _ ?_
  have hd : Disjoint s sᶜ := disjoint_left.mpr fun _ h he => mem_compl.mp he h
  have hu := D.residue_based (u:=footprint G F) hR β
  have hv := boundary_limit hd ((D.core_based hr hθ hs (mem_powerset.mp hi) β t).plus hm)
    hk (hn.times hu) (ha.times (D.force_based sᶜ)) hy hw c hL
  rw [D.residue_split hs hR,
    Matrix.mul_assoc N A,← Matrix.mul_assoc A, (ha.commute hu hd.symm).eq]
  simpa only [Matrix.mul_assoc,add_assoc] using hv

theorem inner_estimate [Nonempty E] (hr : Routed D.label G g α) (θ : R → ℝ) (hG : G.Degree d)
    (hg : D.uniform γ) (hb : 0 ≤ b) (hv : Bound α g b) (hβ : 0 ≤ β)
    (hm : Overlay D.label d M R₀) (he : 0 < ε) (hx : β*t^2 ≤ x)
    (ht : |t| ≤ allowedDew d γ b x ε) (hr' : Real.exp (-(β*γ)) ≤ ε)
    (hy : ∀ i, Priced D.label d (Y i) (p i))
    (hL : Whole L) (hn : 0 < n) (S : Finset (Beats E n)) (N : Mat (Fock Z))
    (s : Finset T) (F : Finset ι) (r : Finset T) :
    ‖D.innerRun G (bundle α g θ) β t s F r M N L Y S‖ ≤
      ε^(F.card+r.card) * (‖N‖ * (∏ a ∈ S, p a.2) * Real.exp R₀) := by
  let f : Beats E n → ℝ := pick S (fun a => p a.2)
  have hf (a) (_ : a ∈ rounds L n) : Priced D.label d (recorded S Y a) (f a) := by
    by_cases he : a ∈ S
    · simpa only [recorded,pick,f,ite_eq_left he] using hy a.2
    simp only [f,recorded,pick,ite_eq_right he]
    exact Or.inl ⟨rfl,le_rfl⟩
  have hh := D.local_bound hr θ hG hg hb hv hβ hm he hx ht hr' (fun _ _ => stride_nonneg E n)
    (round_duration hL hn) hf N s F r
  have hp : ((rounds L n).map f).prod = ∏ a ∈ S, p a.2 := by
    rw [(rounds_full hL n).prod]
    unfold f pick
    rw [← prod_filter]
    simp
  rwa [hp] at hh

end Embed.Layout

end Exciton
