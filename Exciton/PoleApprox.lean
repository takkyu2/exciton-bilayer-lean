module

public import Exciton.PoleColumn

/-! The physical return of the charged pair of islands converges to its one-body test value. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Fermi

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {X I J E : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype E] {g : Net X E} {L : Finset X}
    {x y z : X} {U t b γ a : ℝ} {A B C P : Mat I} {K M N : Mat (Finset X)} {H : Mat (Fock X)}

open Thermal
variable {m n k : ℕ} {D : Mat (Fock X)}

variable {Y R : Type} [Fintype Y] [DecidableEq Y] [Fintype R]
    {f : Net Y R} {O' : Finset Y} {C B' : Matrix X Y ℂ} {Q : Mat (Both X Y)}

variable {A₁ A₂ P₁ : Mat (Fock X)} {B₁ B₂ P₂ : Mat (Fock Y)}
    {δ ρ : ℝ}

variable {i : Magnet.Band L} {j : Magnet.Band O'}
    {V T : Mat (Both X Y)} {ε : ℝ}


theorem approx_return (hg : Proper g) (hs : Alternating g L)
    (hf : Proper f) (ks : Alternating f O') (hv : Flips (signX X Y) V)
    (ht : Test (pairFloor g f) (pairSlope g f) (pairLine X Y i.val j.val) V T a)
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ U : ℝ, U ≤ δ → ∀ h : Connected g U, ∀ k : Connected f U,
      ‖(U:ℂ)*chargeReturn h k i j V - a‖ < ε := by
  obtain ⟨b,hb,hm⟩ := minWeight_exists g
  obtain ⟨c,hc,hn⟩ := minWeight_exists f
  obtain ⟨δ₁,C₁,r₁,h₁,_,_,e₁⟩ := expansion hg hs hb hm
  obtain ⟨δ₂,C₂,r₂,h₂,_,_,e₂⟩ := expansion hf ks hc hn
  obtain ⟨δ₃,h₃,e₃⟩ := Fermi.charge_gap hg hs hb hm
  obtain ⟨r,hw⟩ := pairFree_gap g f
  obtain ⟨δ₄,h₄,he⟩ := scaled_limit ht hw (slope_adj g f) (C₁+C₂)
    (by positivity : 0 < b/4) hε
  refine ⟨min (min δ₁ δ₂) (min δ₃ δ₄),by positivity,fun U hu h k => ?_⟩
  simp only [le_min_iff] at hu
  have hp := h.repels
  obtain ⟨d,hd,hc',hu'⟩ := expansion_pair hg hf hp
    (e₁ U hp.le hu.1.1) (e₂ U hp.le hu.1.2)
  have hlo := e₃ U hp.le hu.2.1
  rw [show U*b/4 = U*(b/4) by ring] at hlo
  have hq := guardX_gap hg hf hp.le (by positivity) hlo
  have hh := product_gap h hs ((band_lo i).trans (band_hi i)) k ks
    ((band_lo j).trans (band_hi j))
  rw [← state_norm h hs k ks i j V a]
  exact he U hp hu.2.2 d hd hc' _ (unionH_hermitian ..) hu' _ (guardX_cut X Y)
    (guardX_comm hg hf U) hq (state h k i j) (rank_cut hh.orth _) (state_line ..)
    (state_eq h hs k ks i j) (guardX_action hv (state_sign ..))

theorem price_returns (h : Connected g U) (k : Connected f U) (i : Magnet.Band L)
    (j : Magnet.Band O') (C : Matrix X Y ℂ) :
    Virtual.price g f U C (h.vec (band_size i)) (k.vec (band_size j)) =
    -(chargeReturn h k i j (hopIn C)ᴴ + chargeReturn h k i j (hopIn C)) := by
  have he := compress_product h k (returns g f U C) (i,j) (i,j)
  change expectation h k i j (returns g f U C) = Virtual.price g f U C (h.vec (band_size i)) (k.vec (band_size j)) at he
  rw [← he]
  simp only [chargeReturn,expectation,returns,stays,hopIn,conjTranspose_conjTranspose,
    Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_add,Matrix.add_mul,Matrix.neg_apply,Matrix.add_apply]

end Fermi

end Exciton
