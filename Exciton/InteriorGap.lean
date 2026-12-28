module

public import Exciton.SectorGap
public import Exciton.LayerRoom

/-! An insulating charge direction in the interior of a compressible band of pair counts. -/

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

variable {f : ℝ → ℝ → ℝ} {μ : ℝ}

variable {z : T → ℂ} {r₀ : ℝ}

variable {l : ι → ℂ}

open Expansion

variable {q : Finset T}

open Cascade
variable {ℰ 𝒜 𝒟 : Finset (Fin n × T)} {o : Fin n × T} {j₁ j₂ : Fin n}

variable {ψ : Fock Z → ℂ} {E : ℝ}

open Filter
variable {a₀ ξ : ℝ}

open Topology

theorem linear_cost [Nonempty T] (hr : Routed D.label G g α) (hd : G.Degree d) (hb : 0 ≤ b) (hw : Bound α g b)
    (hg : D.uniform γ) (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hm : D.margin m p) (hν : 0 < ν) (h : Room p K d γ b τ C ν t)
    (hn : n ≤ Fintype.card Z) (hk : k ≤ Fintype.card Z) :
    2*ν*|(n:ℝ)-k| - ν*(|(n:ℝ)-m| + |(k:ℝ)-m|) ≤
      centeredCost (D.assemble g t) m n k U := by
  obtain ⟨he,hw₀,hc,hv,ht,hs⟩ := h
  let μ := if 0 ≤ (n:ℝ)-k then 2*ν else -(2*ν)
  have hu : |μ| = 2*ν := by
    unfold μ
    split <;> simp [abs_of_pos (by positivity : 0 < 2*ν)]
  have ht' : μ*((n:ℝ)-k) = 2*ν*|(n:ℝ)-k| := by
    unfold μ
    split
    next hs => rw [abs_of_nonneg hs]
    next hs => rw [abs_of_neg (lt_of_not_ge hs),neg_mul,mul_neg]
  rw [← ht']
  exact D.sector_gap hr hd hb hw hg he.le hc hK hν.le hw₀ (by rw [hu]; exact hv)
    ht hm hs hn hk

theorem addition_cost [Nonempty T] (hr : Routed D.label G g α) (hd : G.Degree d) (hb : 0 ≤ b) (hw : Bound α g b)
    (hg : D.uniform γ) (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hm : D.margin m p) (hν : 0 < ν) (h : Room p K d γ b τ C ν t)
    (hn : n ≤ Fintype.card Z) (hk : k ≤ Fintype.card Z)
    (hm' : (n ≤ m ∧ m ≤ k) ∨ (k ≤ m ∧ m ≤ n)) :
    ν*|(n:ℝ)-k| ≤ centeredCost (D.assemble g t) m n k U := by
  refine le_trans (le_of_eq ?_) (D.linear_cost hr hd hb hw hg hK hm hν h hn hk)
  rcases hm' with ⟨hl,hu⟩|⟨hl,hu⟩
  · have ha : (n:ℝ) ≤ m := by exact_mod_cast hl
    have hb' : (m:ℝ) ≤ k := by exact_mod_cast hu
    rw [abs_of_nonpos (sub_nonpos.mpr (ha.trans hb')),abs_of_nonpos (sub_nonpos.mpr ha),
      abs_of_nonneg (sub_nonneg.mpr hb')]
    ring
  have ha : (k:ℝ) ≤ m := by exact_mod_cast hl
  have hb' : (m:ℝ) ≤ n := by exact_mod_cast hu
  rw [abs_of_nonneg (sub_nonneg.mpr (ha.trans hb')),abs_of_nonneg (sub_nonneg.mpr hb'),
    abs_of_nonpos (sub_nonpos.mpr ha)]
  ring

theorem one_cost [Nonempty T] (hr : Routed D.label G g α) (hd : G.Degree d) (hb : 0 ≤ b) (hw : Bound α g b)
    (hg : D.uniform γ) (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hm : D.margin m p) (hν : 0 < ν) (h : Room p K d γ b τ C ν t)
    (hn : n ≤ Fintype.card Z) (hk : k ≤ Fintype.card Z) (hx : OneParticle m n k) :
    ν ≤ centeredCost (D.assemble g t) m n k U := by
  have hh := D.addition_cost hr hd hb hw hg hK hm hν h hn hk (by unfold OneParticle at hx; omega)
  rwa [(Cold.one_cost hx).1,mul_one] at hh

end Layout

end Embed

end Exciton
