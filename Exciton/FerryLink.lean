module

public import Exciton.FerryBound

/-! A microscopic two-island transfer with a controlled coefficient in either orientation. -/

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

open Kraus
variable (f e : D.Config) {J : Finset ι}

def sendTo (a c : T) := D.unit a (f a) (e a) * D.unit c (e c) (f c)

def lane (G : Links T ι) (g : Net Z R) (α : R → ι) (w : ℝ) (a c : T) :=
  ∃ i, G.ends i = {a,c} ∧
    Part (w • D.sendTo f e a c) (-D.second G (bundle α g 0) i)

def fareAt (G : Links T ι) (g : Net Z R) (α : R → ι) (i : ι) (u : ℝ) :=
  -(D.spinMatrix G g α i u 0) (f (G.l i),e (G.r i)) (e (G.l i),f (G.r i))

omit [Fintype T] [Fintype ι] [Fintype Z] in
theorem fareAt_pos (u : ℝ)
    (hn : D.contactMatrix G g α i ≠ 0)
    (hl : (e (G.l i)).val = (f (G.l i)).val + 1)
    (hr : (e (G.r i)).val = (f (G.r i)).val + 1) :
    0 < D.fareAt f e G g α i u := by
  have hb (a : T) (h : (e a).val = (f a).val + 1) :
      (D.piece a).leftᶜ.card < (D.piece a).left.card := by
    have := band_lo (f a); have := band_hi (e a); omega
  let s : D.Ends G i := (f (G.l i),e (G.r i))
  let r : D.Ends G i := (e (G.l i),f (G.r i))
  have hs : Virtual.step r s := ⟨hl,hr⟩
  simp only [fareAt,spinMatrix,phasedLaw,Virtual.phase,Complex.ofReal_zero,zero_mul,
    Complex.exp_zero,inv_one,one_pow,sub_self,zero_smul,add_zero]
  exact (spin_sign _ _ (hb _ hl) (hb _ hr) hn u s r (step_ne hs).symm).2 hs

omit [Fintype T] [Fintype ι] in
theorem send_part (hr : Routed D.label G g α) (hu : D.matched G g α i u) (hw : 0 ≤ w)
    (hle : w ≤ (D.fareAt f e G g α i u).re) :
    Part (w • D.sendTo f e (G.l i) (G.r i)) (-D.second G (bundle α g 0) i) := by
  have hh := D.one_second hr hu (f (G.l i),e (G.r i)) (e (G.l i),f (G.r i))
  have hc := D.carry_event G i (f (G.l i),e (G.r i)) (e (G.l i),f (G.r i))
  have hz : 0 ≤ D.fareAt f e G g α i u := D.score_sign hu _ _
  have hv : (w:ℂ) ≤ D.fareAt f e G g α i u :=
    ⟨hle,by rw [Complex.ofReal_im]; exact (Complex.nonneg_iff.mp hz).2⟩
  apply Part.trans _ hh
  refine ⟨hc.scale hw,?_⟩
  change Carrier (D.fareAt f e G g α i u • D.sendTo f e (G.l i) (G.r i) - w • D.sendTo f e (G.l i) (G.r i))
  rw [← Complex.coe_smul,← sub_smul]
  exact hc.weight (sub_nonneg.mpr hv)

end Layout

end Embed

end Exciton
