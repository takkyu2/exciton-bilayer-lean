module

public import Exciton.MatchFilling
public import Exciton.MatchSides
public import Exciton.MatchSite

/-! The same Hamiltonian parameters and particle numbers in both comparisons on each box. -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
variable {K ρ : ι → ℝ} {ε : ℝ} {L : ℕ} {W : (Point N → ℝ) → ℝ}

open Plateau
variable {p q j n l : ℕ} [NeZero q] {a : ι}
variable {U v ω δ B c tol b β : ℝ}

theorem common_box (hp : 0 < p) (hpq : p < q) (ha : 2*p ≠ q)
    (hd : 2 ≤ Fintype.card ι) (hi : Fintype.card ι ≤ 3) (a : ι)
    (hv : 0 < v) (hvc : v ≤ insulatorCutoff q) (hu : 0 < U) (huc : U ≤ Cold.scale)
    {w : Edge P → ℝ}
    (hs : skew p q ∈ Set.Icc δ (1-2*ω))
    (hc : AlignmentWindow P w U v ω δ B c tol b (physicalRange a q j) j) :
    SameBox P w a p q U v B c b j := by
  obtain ⟨l₀,hl⟩ := common_dark hp hpq ha hd hi a hv hvc hu huc P
  obtain ⟨n,L,M,hn,_,σ,_,hg⟩ := hc
  refine ⟨max (max 3 l₀) (max M (2*physicalRange a q j)),?_⟩
  intro l h inst N S V
  obtain ⟨⟨h3,hl'⟩,hM,hr⟩ := (show (3 ≤ l ∧ l₀ ≤ l) ∧ M ≤ l ∧ 2*physicalRange a q j ≤ l by
    simpa only [max_le_iff] using h)
  obtain ⟨m,hm,hm₀,hm',hD⟩ := hl l hl'
  refine ⟨m,hm,hm₀,hm',hD,?_⟩
  intro β hβ ht
  obtain ⟨K,κ,_,_,_,_,hf⟩ := hg _ ht _ hs
  have hn' (i : ι) : l ≤ N i := Nat.le_mul_of_pos_left _ (NeZero.pos (2*q))
  have he (i : ι) : Even (P i*N i) :=
    Even.mul_left (Even.mul_right (Even.mul_right even_two q) l) _
  obtain ⟨x,hx,hg'⟩ := hf N (fun i => h3.trans (hn' i)) he
    (hM.trans ((hn' a).trans (enough_cells a)))
  exact select_pair a (range_positive a q j) (hr.trans (hn' a)) (Nat.zero_le j |>.trans_lt hn)
    hx (hg' β hβ (div_mul_cancel₀ _ hu.ne').symm m hm'.le (skew_eq hm))


end Torus

end Exciton
