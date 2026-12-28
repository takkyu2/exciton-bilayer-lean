module

public import Exciton.VortLive

/-! Exhaust all contacts at a given separation, in every branch of the positive mixture. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


variable {B : ℕ} {D R : ℝ} {P Q S : Packet N}

variable {F G : List (ℕ × Packet N)} {L M : List (Packet N)} {W : List (Packet N) → Prop}

theorem exhaust (h : Live B n D R F L)
    (finish : ∀ M, Live B n D R F M → M.Pairwise (distant n) → Mixture W (M ++ F.map Prod.snd)) :
    Mixture W (L ++ F.map Prod.snd) := by
  induction hlen : L.length using Nat.strong_induction_on generalizing L with
  | ind k ih =>
    by_cases hs : L.Pairwise (distant n)
    · exact finish L h hs
    obtain ⟨P,Q,M,e,he⟩ := find_pair hs
    unfold distant apart at he
    push Not at he
    obtain ⟨x,hx,y,hy,hxy⟩ := he
    obtain ⟨ha,hb,hc,hd⟩ := (h.perm e).quartet hx hy hxy
    have hh : M.length+1 < k := by
      rw [← hlen,e.length_eq]
      simp
    refine .perm (e.append_right _) ?_
    simp only [List.cons_append]
    exact .step (ih _ hh ha rfl) (ih _ hh hb rfl) (ih _ hh hc rfl) (ih _ hh hd rfl)

omit [DecidableEq ι] [Fintype ι] [∀ i, NeZero (N i)] in
theorem readout_next (L : List (Packet N)) (f) :
    readout (L.map Packet.next) f = readout L f := by
  induction L with
  | nil => rfl
  | cons P L ih =>
    rw [List.map_cons,readout,readout,ih]
    rfl

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem Mixture.next (h : Mixture W (L.map Packet.next ++ M)) : Mixture W (L ++ M) :=
  .equal (fun f => by rw [readout_append,readout_append,readout_next]) h

end Exciton.Boreas.Vortex
