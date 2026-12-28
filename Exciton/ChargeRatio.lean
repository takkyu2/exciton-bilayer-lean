module

public import Exciton.CountWindow

/-! Physical free energy control by one charge step in a volume-independent weak-hopping window. -/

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

def fare (p K d : ℕ) (β γ b t : ℝ) :=
  moveCost p K (amount K β γ (strength γ b d) t)

theorem fare_ge (p K d : ℕ) (he : 0 ≤ β) (hg : 0 < γ) (b t : ℝ) :
    0 ≤ fare p K d β γ b t := by
  have := amount_ge K he hg (strength γ b d) t
  unfold fare moveCost
  positivity

theorem charge_ratio [Nonempty T] (hr : Routed D.label G g α) (θ : R → ℝ)
    (hd : G.Degree d) (hb : 0 ≤ b) (hw : Bound α g b) (hg : D.uniform γ)
    (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hβ : 0 < β) (ht : |t| ≤ weakRadius p K γ b d) (hc : winter p K γ ≤ β)
    (hm : D.margin m p) (n : ℕ) :
    Exciton.Z (D.assemble g t) n U β (D.twist θ) (-D.twist θ) ≤
      Real.exp (fare p K d β γ b t * |(n:ℝ)-m|) *
        Exciton.Z (D.assemble g t) m U β (D.twist θ) (-D.twist θ) := by
  obtain ⟨hh,hs⟩ := count_window hg.1 hb ht hc
  have hu := D.packet_ratio hr θ hd hb hw hg hh hK hβ hs hm n
  rw [D.packet_eq hr.proper,D.packet_eq hr.proper,mul_left_comm (Real.exp (_ * |(n:ℝ)-m|))] at hu
  exact le_of_mul_le_mul_left hu (Real.exp_pos _)

theorem charge_free [Nonempty T] (hr : Routed D.label G g α) (θ : R → ℝ)
    (hd : G.Degree d) (hb : 0 ≤ b) (hw : Bound α g b) (hg : D.uniform γ)
    (hK : ∀ a, Fintype.card (D.piece a).X ≤ K)
    (hβ : 0 < β) (ht : |t| ≤ weakRadius p K γ b d) (hc : winter p K γ ≤ β)
    (hm : D.margin m p) (hn : n ≤ Fintype.card Z) :
    free (D.assemble g t) m U β (D.twist θ) (-D.twist θ) -
      free (D.assemble g t) n U β (D.twist θ) (-D.twist θ) ≤
      fare p K d β γ b t / β * |(n:ℝ)-m| := by
  have hu := D.charge_ratio hr θ hd hb hw hg hK hβ ht hc hm n
  have hl := Real.log_le_log (Z_pos _ hn _ _ _ _) hu
  rw [Real.log_mul (Real.exp_pos _).ne' (Z_pos _ (D.margin_fits hm) _ _ _ _).ne',Real.log_exp] at hl
  rw [free,free,← sub_div,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hβ]
  linarith

end Layout

end Embed

end Exciton
