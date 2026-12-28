module

public import Exciton.LieDensity

/-! Summable exponential support weights on all higher orders through a fixed region. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Circuit

open Weak Virtual
open scoped ComplexOrder ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A B C D P Q S : Mat I} {W : Matrix I J ℂ} {a b c d t : ℝ}
variable {E : Type} [Fintype E] {R V F : E → Mat I}
variable [DecidableEq E] {N : E → Finset E} {Δ : ℕ} {T : Finset E} {e : E}

def loadAt (A : Mat I) (R V : E → Mat I) (t r : ℝ) (T : Finset E) (n : ℕ) :=
  r^(n+1) * ∑ e, incident A R V t T n e

theorem Interaction.weight_le (h : Interaction A R V N Δ a b) (hk : Cover N)
    {r : ℝ} (hr : 0 ≤ r) (T : Finset E) (t : ℝ) (n : ℕ) :
    loadAt A R V t r T n ≤
      (r*T.card*b*|t|)*(r*(2*a*Δ^2*|t|))^n := by
  apply (mul_le_mul_of_nonneg_left (h.density hk t T n) (pow_nonneg hr (n+1))).trans_eq
  rw [pow_succ,mul_pow r]
  ring

theorem Interaction.weight_tail (h : Interaction A R V N Δ a b) (hk : Cover N)
    {r : ℝ} (hr : 0 ≤ r) (ht : r*(2*a*Δ^2*|t|) ≤ 1/2) (T : Finset E) (k : ℕ) :
    Summable (fun n => loadAt A R V t r T (n+k)) ∧
      ∑' n, loadAt A R V t r T (n+k) ≤
        2*(r*T.card*b*|t|)*(r*(2*a*Δ^2*|t|))^k := by
  let q := r*(2*a*Δ^2*|t|)
  let w := r*T.card*b*|t|
  have ha := h.nonneg
  have hb := h.size
  have hq : 0 ≤ q := by unfold q; positivity
  have hw : 0 ≤ w := by unfold w; positivity
  have hs := (hasSum_geometric_of_lt_one hq (ht.trans_lt (by norm_num))).mul_left (w*q^k)
  have hd (n : ℕ) : loadAt A R V t r T (n+k) ≤ w*q^k*q^n := by
    apply (h.weight_le hk hr _ _ _).trans_eq
    rw [pow_add]; unfold w q; ring
  have hx := Summable.of_nonneg_of_le (fun n => show 0 ≤ loadAt A R V t r T (n+k) by
    unfold loadAt incident; positivity) hd hs.summable
  refine ⟨hx,(hx.tsum_le_tsum hd hs.summable).trans ?_⟩
  rw [hs.tsum_eq]
  have hq' : q ≤ 1/2 := ht
  have hi : (1-q)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-q)]; linarith
  change w*q^k*_ ≤ 2*w*q^k
  rw [mul_assoc 2 w,mul_comm 2]
  gcongr


end Circuit

end Exciton
