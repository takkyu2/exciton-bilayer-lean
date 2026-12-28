module

public import Exciton.EncloseWave

/-! The product of the two number filters is the original canonical projection. -/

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

open Defect Coupled
variable {m k n : ℕ} {A : Mat (Fock Z)}

omit [Fintype T] [DecidableEq T] in
theorem filters (s : Finset T) (hm : m < n) (hn : Fintype.card Z < n) :
    ∑ p : Fin n × Fin n, modulation (D.enclosed s) m p * modulation (D.remaining s) 0 p =
      ((n:ℂ)*n) • sectionAt Z m m := by
  ext i j
  by_cases he : i = j
  · subst j
    have hh (b : Bool) (a : Fin n) :
        wave a (D.enclosed s b i - m) * wave a (D.remaining s b i - ↑(0:ℕ)) =
          wave a ((kind b i:ℝ)-m) := by
      rw [← wave_add,Nat.cast_zero,sub_zero,sub_add_eq_add_sub,D.enclosed_add]
    have hk : ∀ p : Fin n × Fin n,
        (modulation (D.enclosed s) m p * modulation (D.remaining s) 0 p) i i =
        wave p.1 ((i.1.card:ℝ)-m) * wave p.2 ((i.2.card:ℝ)-m) := by
      intro p
      rw [modulation,modulation,diagonal_mul_diagonal,diagonal_apply_eq,mul_mul_mul_comm,
        hh,hh]
      rfl
    simp only [Matrix.sum_apply,hk,Fintype.sum_prod_type,← mul_sum,← sum_mul,
      wave_sum hm ((card_le_univ i.1).trans_lt hn),wave_sum hm ((card_le_univ i.2).trans_lt hn)]
    simp [sectionAt,counts,ite_and]
    split_ifs <;> rfl
  simp [modulation,diagonal_mul_diagonal,Matrix.sum_apply,sectionAt,he]

def markMap (G : Links T ι) (V : ι → Mat (Fock Z)) (β t : ℝ)
    (F : Finset ι) (r : Finset T) (M : Mat (Fock Z)) : Mat (Fock Z) →ₗ[ℂ] ℂ where
  toFun := D.markedSample G V β t F r M
  map_add' H K := by
    simp only [markedSample,Expansion.mixed,Matrix.add_mul,meanTrace,trace_add,add_div,
      mul_add,sum_add_distrib]
  map_smul' c H := by
    simp only [markedSample,Expansion.mixed,Matrix.smul_mul,meanTrace,trace_smul,
      RingHom.id_apply,smul_eq_mul]
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring

theorem canonical_local (L : Mat (Fock Z) →ₗ[ℂ] ℂ)
    (hn : Based D.label s N) (ha : Based D.label sᶜ A) (hA : ‖A‖ ≤ 1)
    (h : ∀ N' A', Based D.label s N' → Based D.label sᶜ A' → ‖N'‖ ≤ ‖N‖ →
      ‖A'‖ ≤ 1 → ‖L (N'*A')‖ ≤ C) (m : ℕ) :
    ‖L (N*A*sectionAt Z m m)‖ ≤ C := by
  let n := m + Fintype.card Z + 1
  have hp : 0 < n := by unfold n; omega
  have hn' : m < n := by unfold n; omega
  have hc : Fintype.card Z < n := by unfold n; omega
  have hh (p : Fin n × Fin n) :
      ‖L (N*A*(modulation (D.enclosed s) m p * modulation (D.remaining s) 0 p))‖ ≤ C := by
    have hi := D.modulation_based (D.enclosed_based s) m p
    have ho := D.modulation_based (D.remaining_based s) 0 p
    have he : Disjoint sᶜ s := disjoint_compl_left
    rw [← Matrix.mul_assoc,Matrix.mul_assoc N A,(ha.commute hi he).eq,
      ← Matrix.mul_assoc,Matrix.mul_assoc (N * _)]
    refine h _ _ (hn.times hi) (ha.times ho) ?_ ?_
    · simpa only [modulation_norm,mul_one] using norm_mul_le N (modulation (D.enclosed s) m p)
    exact (norm_mul_le ..).trans (by rw [modulation_norm,mul_one]; exact hA)
  have hu := (norm_sum_le _ _).trans (sum_le_sum (s:=univ) fun i _ => hh i)
  rw [← map_sum,← Matrix.mul_sum,D.filters s hn' hc,Matrix.mul_smul,map_smul,smul_eq_mul,
    norm_mul,norm_mul,Complex.norm_natCast,sum_const,card_univ,Fintype.card_prod,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul] at hu
  exact le_of_mul_le_mul_left hu (by positivity)

end Embed.Layout

end Exciton
