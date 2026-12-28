module

public import Exciton.VortBranch

/-! Index a finite product of ternary factors by its choices of signs. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

variable {B k : ℕ} {D R Λ : ℝ} {A : ι → ℝ} {P : Packet N}
variable {b : Edges N} {u : Point N → ι → ℝ}
variable {F G H : List (ℕ × Packet N)} {L M : List (Packet N)} {Q : Packet N}
    {f : Raw N → ℝ} {v : Raw N} {q : Faces N}

variable {c : Row F → Point N} {e : Row F → Edges N}

variable {J : Type} [Fintype J] {a : ι}

open Real


def rawBatch (F : List (ℕ × Packet N)) (σ : Row F → Label) :=
  ∑ i, signed (packAt F i).val (σ i)

section
omit [DecidableEq ι] [Fintype ι] [∀ i, NeZero (N i)]

theorem labels_succ (f : (Fin (n+1) → Label) → ℝ) :
    ∑ σ, f σ = ∑ t, ∑ σ : Fin n → Label, f (Fin.cons t σ) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Label)).sum_comp f,Fintype.sum_prod_type]
  rfl

theorem rawBatch_cons (n : ℕ) (P : Packet N) (t : Label) (σ : Row F → Label) :
    rawBatch ((n,P)::F) (Fin.cons t σ) = signed P.val t + rawBatch F σ := by
  unfold rawBatch
  erw [Fin.sum_univ_succ (n:=F.length)]
  simp only [Fin.cons_zero,Fin.cons_succ]
  rfl

theorem fees_cons (n : ℕ) (P : Packet N) (t : Label) (σ : Row F → Label) :
    Bath.total (fees ((n,P)::F)) (Fin.cons t σ) = -bias P.fee t + Bath.total (fees F) σ := by
  unfold Bath.total
  erw [Fin.sum_univ_succ (n:=F.length)]
  simp only [Fin.cons_zero,Fin.cons_succ]
  rfl

theorem act_read (F : List (ℕ × Packet N)) (f : Raw N → ℝ) (v : Raw N) :
    readout (F.map Prod.snd) f v = ∑ σ, exp (-Bath.total (fees F) σ) * f (v+rawBatch F σ) := by
  induction F generalizing v with
  | nil =>
    have : IsEmpty (Row ([] : List (ℕ × Packet N))) := ⟨fun i => Fin.elim0 i⟩
    rw [Fintype.sum_subsingleton _ (fun _ => none)]
    simp [rawBatch,Row,Bath.total,readout]
  | cons p F ih =>
    obtain ⟨n,P⟩ := p
    rw [List.map_cons,readout,tri_sum]
    erw [labels_succ (n:=F.length)]
    apply sum_congr rfl
    intro t _
    rw [ih,mul_sum]
    apply sum_congr rfl
    intro σ _
    rw [fees_cons,rawBatch_cons,neg_add,neg_neg,exp_add,mul_assoc,add_assoc]

end

omit [Fintype ι] [∀ i, NeZero (N i)] in
theorem Tail.read (T : Tail L J) (F : List (ℕ × Packet N)) (f : Raw N → ℝ) :
    readout (L++F.map Prod.snd) f 0 =
    ∑ j, exp (T.fee j) * ∑ σ, exp (-Bath.total (fees F) σ) * f (T.raw j+rawBatch F σ) := by
  rw [readout_append,T.sum]
  simp_rw [act_read]

end Exciton.Boreas.Vortex
