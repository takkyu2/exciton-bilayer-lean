module

public import Exciton.PassagePrice

/-! Reflected trace estimate in the exact exterior low space, with no dimensional or volume loss. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Passage

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {I A : Type} [Fintype I] [DecidableEq I] {H P N : Mat I}
    {k : ℕ} {b t : ℝ} {l : List A} {Y : A → Mat I}

theorem to_row (v : List (Mat I)) :
    ∃ V : Fin v.length → Mat I, Cascade.row V = v.prod ∧ ∀ i, V i ∈ v := by
  induction v with
  | nil => exact ⟨Fin.elim0,rfl,fun i => Fin.elim0 i⟩
  | cons a v ih =>
    obtain ⟨V,hv,hi⟩ := ih
    refine ⟨Fin.cons a V,?_,?_⟩
    · rw [List.prod_cons,← hv]
      simp [Cascade.row]
    intro i
    cases i using Fin.cases with
    | zero => simp
    | succ i => simp [hi i]

theorem abs_list {v : List (Mat I)} (he : v.length = k+k) (hk : 0 < k)
    (hv : ∀ M ∈ v, Ribbon.shade k M ≤ b) (hn : ‖N‖ ≤ 1) :
    ‖(N * v.prod).trace‖ ≤ b := by
  obtain ⟨V,hr,hi⟩ := to_row v
  rw [← hr]
  exact test_abs he hk (fun i => hv _ (hi i)) hn

theorem projected_shade (hh : H.IsHermitian) (hp : Cut P) (hc : Commute P H)
    (ht : k * t = 1) :
    Ribbon.shade k (P * exp ((1/2:ℝ) • t • H)) = (P * exp H).trace.re := by
  have hk : k ≠ 0 := by rintro rfl; simp at ht
  have he : (exp ((1/2:ℝ) • t • H))ᴴ = exp ((1/2:ℝ) • t • H) := by
    rw [← Matrix.exp_conjTranspose,conjTranspose_smul,conjTranspose_smul,
      star_trivial,star_trivial,hh.eq]
  have hq : P^k = P := by
    clear ht
    induction k with
    | zero => contradiction
    | succ k ih =>
      cases k with
      | zero => rw [pow_one]
      | succ k => rw [pow_succ,ih (by omega),hp.square]
  have hc' := (hc.smul_right t).exp_right
  rw [Ribbon.shade,conjTranspose_mul,he,hp.adj.eq,← Matrix.mul_assoc,
    Matrix.mul_assoc P,exp_half,Matrix.mul_assoc,← hc'.eq,← Matrix.mul_assoc,hp.square,
    hc'.mul_pow,hq,← Matrix.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,ht,one_smul]

def halves (l : List A) (Y : A → Mat I) (B : Mat I) :=
  l.flatMap fun a => [Y a * B,B]

omit [DecidableEq I] in
theorem halves_count (l : List A) (Y : A → Mat I) (B : Mat I) :
    (halves l Y B).length = l.length + l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [halves,List.flatMap_cons,List.length_append,List.length_cons,
      List.length_nil] at ih ⊢
    omega

theorem halves_shade (hy : ∀ a, ‖Y a‖ ≤ 1) (l : List A) (B : Mat I) (k : ℕ) :
    ∀ M ∈ halves l Y B, Ribbon.shade k M ≤ Ribbon.shade k B := by
  intro M hm
  obtain ⟨a,_,h⟩ := List.mem_flatMap.mp hm
  rcases List.mem_cons.mp h with rfl|h
  · exact shade_left k (hy a) _
  rw [List.mem_singleton.mp h]

theorem halves_chain (hp : Cut P) (hc : Commute P H) (hy : ∀ a, Commute P (Y a))
    (hl : l ≠ []) (t : ℝ) :
    (halves l Y (P * exp ((1/2:ℝ) • t • H))).prod =
      P * chain l (fun _ => t) Y H := by
  let B := P * exp ((1/2:ℝ) • t • H)
  have hq : B * B = P * exp (t • H) := by
    unfold B
    rw [← Matrix.mul_assoc,Matrix.mul_assoc P,
      (((hc.smul_right t).smul_right (1/2:ℝ)).exp_right).symm.eq,
      ← Matrix.mul_assoc,hp.square,Matrix.mul_assoc,exp_half]
  have hr (a : A) : Y a * B * B = P * (Y a * exp (t • H)) := by
    rw [Matrix.mul_assoc,hq,← Matrix.mul_assoc,(hy a).symm.eq,Matrix.mul_assoc]
  induction l with
  | nil => contradiction
  | cons a l ih =>
    change (halves (a::l) Y B).prod = _
    rw [show halves (a::l) Y B = [Y a * B,B] ++ halves l Y B from rfl,
      List.prod_append,List.prod_cons,List.prod_cons,List.prod_nil,Matrix.mul_one,hr,cons]
    by_cases he : l = []
    · subst l; simp [halves]
    rw [ih he,← Matrix.mul_assoc,Matrix.mul_assoc P,
      ((hy a).mul_right (hc.smul_right t).exp_right).symm.eq,
      ← Matrix.mul_assoc,hp.square,Matrix.mul_assoc]

theorem chain_trace (hh : H.IsHermitian) (hp : Cut P) (hc : Commute P H)
    (hy : ∀ a, Commute P (Y a)) (hn : ‖N‖ ≤ 1) (hw : ∀ a, ‖Y a‖ ≤ 1)
    (ht : l.length * t = 1) :
    ‖(N * P * chain l (fun _ => t) Y H).trace‖ ≤ (P * exp H).trace.re := by
  have hl : l ≠ [] := by rintro rfl; simp at ht
  rw [Matrix.mul_assoc,← halves_chain hp hc hy hl]
  exact (abs_list (halves_count ..) (List.length_pos_iff.mpr hl) (halves_shade hw l _ _) hn).trans_eq
    (projected_shade hh hp hc ht)

end Passage

end Exciton
