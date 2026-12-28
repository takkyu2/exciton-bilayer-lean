module

public import Exciton.AvensWrap
public import Exciton.VaultScale
public import Exciton.LustreSpec

/-! Row sums of the charge-projected mixed differences, and a periodic even extension. -/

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


def edgeCost (ε : ℝ) (e f : Edge N) :=
  ε * (fall e.1 f.1 + 1/Fintype.card (Point N))

theorem edgeCost_nn (hp : 0 ≤ ε) (e f : Edge N) : 0 ≤ edgeCost ε e f :=
  mul_nonneg hp (add_nonneg (fall_nn _ _) (by positivity))

theorem edgeCost_rows (hd : Fintype.card ι ≤ 3) (hp : 0 ≤ ε) (e : Edge N) :
    ∑ f, edgeCost ε e f ≤ 1032*ε := by
  have ha : (Fintype.card ι:ℝ) ≤ 3 := by exact_mod_cast hd
  have hh : ∑ j, fall e.1 j ≤ 343 := (geometric e.1).trans (dim_cost hd)
  have hc : (Fintype.card (Point N):ℝ) ≠ 0 := by positivity
  rw [Fintype.sum_prod_type]
  simp only [edgeCost,sum_const,card_univ,nsmul_eq_mul,← mul_sum,sum_add_distrib]
  rw [mul_one_div,div_self hc]
  have hx : 0 ≤ ∑ j, fall e.1 j := sum_nonneg fun _ _ => fall_nn _ _
  exact (mul_le_mul ha (mul_le_mul_of_nonneg_left (add_le_add_left hh 1) hp)
    (by positivity) (by norm_num)).trans_eq (by ring)

theorem edgeCost_cols (hd : Fintype.card ι ≤ 3) (hp : 0 ≤ ε) (f : Edge N) :
    ∑ e, edgeCost ε e f ≤ 1032*ε := by
  have he (e : Edge N) : edgeCost ε e f = edgeCost ε f e := by rw [edgeCost,edgeCost,fall_rev]
  simp_rw [he]
  exact edgeCost_rows hd hp f

structure SymmetricExtension (ε : ℝ) (H : (Point N → ℝ) → ℝ)
    (J : (Edge N → ℝ) → ℝ) : Prop where
  on_slope : ∀ t, J (slope t) = H t
  shift : ∀ A e, J (A+Pi.single e (2*Real.pi)) = J A
  even : ∀ A, J (-A) = J A
  regular : FlatBound J (edgeCost ε)

theorem even_extension (h : BondLocal ε W) (he : ∀ t, W (-t) = W t) :
    ∃ J, SymmetricExtension ε W J := by
  obtain ⟨J,h₀,hp,hf⟩ := h
  have hd : FlatBound J (edgeCost ε) := fun t e f u v _ _ => hf t e f u v
  refine ⟨evenPart J,fun t => ?_,shift_evenPart hp,evenPart_neg _,hd.evenPart⟩
  have hn : -slope t = slope (-t) := by
    funext e
    simp only [slope,Pi.neg_apply]
    ring
  have ht (t) : J (slope t) = W t := (h₀ t).symm
  rw [evenPart,hn,ht,ht,he]
  ring

end Trails


end Torus

end Exciton
