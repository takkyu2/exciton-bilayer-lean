module

public import Exciton.Intensive

/-! Positive canonical spin trace and a direct bound for the log partition function per component. -/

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

omit [DecidableEq T] [DecidableEq Z] in
theorem span_size : D.first + D.last = Fintype.card Z := by
  have he := Fintype.card_congr (Equiv.ofBijective D.atSite D.bijective)
  change Fintype.card (Σ a, (D.piece a).X) = Fintype.card Z at he
  rw [Fintype.card_sigma] at he
  rw [first,last,← sum_add_distrib,← he]
  exact sum_congr rfl fun a _ => card_compl_add_card _

omit [DecidableEq T] [DecidableEq Z] in
theorem margin_fits [Nonempty T] (hm : D.margin m p) : m ≤ Fintype.card Z := by
  have he : m < D.last := by
    by_contra! hh
    have hs := hm.2
    rw [Nat.sub_eq_zero_of_le hh,mul_zero] at hs
    exact (not_lt.mpr hs) Fintype.card_pos
  rw [← D.span_size]
  omega

theorem log_shift {e u v z : ℝ} (hu : 0 < u)
    (h : Real.exp (-z) * v ≤ Real.exp e * u ∧ Real.exp e * u ≤ Real.exp z * v) :
    0 < v ∧ |Real.log u + e - Real.log v| ≤ z := by
  have hv := pos_of_mul_pos_right ((mul_pos (Real.exp_pos e) hu).trans_le h.2) (Real.exp_pos z).le
  have hl := Real.log_le_log (mul_pos (Real.exp_pos _) hv) h.1
  have hr := Real.log_le_log (mul_pos (Real.exp_pos _) hu) h.2
  rw [Real.log_mul (Real.exp_pos _).ne' hv.ne',Real.log_exp,
    Real.log_mul (Real.exp_pos _).ne' hu.ne',Real.log_exp] at hl
  rw [Real.log_mul (Real.exp_pos _).ne' hu.ne',Real.log_exp,
    Real.log_mul (Real.exp_pos _).ne' hv.ne',Real.log_exp] at hr
  exact ⟨hv,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem spin_log [Nonempty T] (h : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ)
    (hd : G.Degree d) (hg : D.uniform γ) (hb : 0 ≤ b) (hw : Bound α g b)
    (hK : ∀ a, Fintype.card (D.piece a).X ≤ K) (hm : D.margin m p)
    (hx : 0 < x) (he : β*t^2=x) (ht : |t| ≤ spinRadius p K x b γ d) :
    let z := Exciton.Z (D.assemble g t) m U β (D.twist θ) (-(D.twist θ))
    let s := D.spinZ m (D.network G g α δ ϕ) x
    0 < s ∧ |(Real.log z + β*D.offset - Real.log s) / Fintype.card T| ≤
      slope p K x b γ d * |t| := by
  obtain ⟨hs,hl⟩ := log_shift (Z_pos _ (D.margin_fits hm) _ _ _ _)
    (D.spin_pressure h hθ hd hg hb hw hK hm hx he ht)
  refine ⟨hs,?_⟩
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card T)),div_le_iff₀' (by positivity)]
  exact hl

end Layout

end Embed

end Exciton
