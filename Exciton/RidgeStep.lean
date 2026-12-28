module

public import Exciton.RidgeSplit

/-! A single recurrence for partial patches that cover the inner ball or preserve a cut. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas
set_option backward.isDefEq.respectTransparency false

open Torus Glaze
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s h m n : ℕ} {A : ι → ℝ} {u v : Point N → ℝ}

variable {p q w : Wind N} {k : Slot ι} {S T : Finset (Point N)}
    {X Y Z : Wind N →ₗ[ℝ] Wind N} {l b : List (Wind N)}

variable {F : ℕ → Finset (Point N)} {α β γ : ℝ} {a : ι}


structure Ledge (o : Point N) (a : ι) (S T U : Finset (Point N)) (h r : ℕ) : Prop where
  narrow : T ⊆ ball o h
  wide : ball o (r+1) ⊆ U
  pos : 0 < h
  size : jump*h ≤ r
  side : r ≤ N a
  fork : ball o r ⊆ S ∨ Cut S U

variable {U : Finset (Point N)}

theorem Ledge.sub (g : Ledge o a S T U h r) : T ⊆ U := by
  have he := g.size
  unfold jump at he
  exact g.narrow.trans ((ball_inc o (by omega : h ≤ r+1)).trans g.wide)

theorem Ledge.harm (g : Ledge o a S T U h r) (hc : Coeff A)
    (hp : Calm A (ball o r) p) : 1024 * part T p ≤ part U p :=
  (mul_le_mul_of_nonneg_left (part_inc g.narrow p) (by norm_num : (0:ℝ) ≤ 1024)).trans
    ((hp.small Subset.rfl hc a g.side g.size g.pos).trans
      (part_inc ((ball_inc _ (Nat.le_succ r)).trans g.wide) p))

theorem Ledge.step (g : Ledge o a S T U h r) (hc : Coeff A) (hq : Patch A S l) (p : Wind N) :
    part T (cov l p) ≤ 3 * part U p + part U (cov l p) / 64 := by
  rcases g.fork with hs|hs
  · let z := cov l (trim U p)
    let y := cov l p
    have hz (V : Finset (Point N)) : part V z ≤ part U p :=
      (part_le _ z).trans ((pow_le_pow_left₀ (norm_nonneg _) (hq.frame.contract _) 2).trans_eq
        (trim_norm U p))
    have he : 1024 * part T (y-z) ≤ part U (y-z) := by
      unfold y z
      rw [← map_sub]
      exact g.harm hc (remote hq (fun x hx => off_cut U p x (g.wide hx)) hs)
    have hf := part_plus T z (y-z)
    rw [add_sub_cancel] at hf
    change part T y ≤ 3 * part U p + part U y / 64
    linarith only [he,hf,hz T,hz U,part_minus U y z,part_nn U p,part_nn U y]
  linarith only [part_inc g.sub (cov l p),hs.contract hq p,part_nn U p,part_nn U (cov l p)]

end Exciton.Boreas
