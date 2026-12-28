module

public import Exciton.VortFreeze

/-! End-to-end branching from unseparated seeds to separated neutral groups and at most one remainder. -/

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

def Final (B n : ℕ) (D R : ℝ) (M : List (Packet N)) :=
  ∃ F L, M = L ++ F.map Prod.snd ∧ Frozen B n D R F ∧ Live B n D R F L ∧ L.length ≤ 1

def covers (N : ι → ℕ) [∀ i, NeZero (N i)] (n : ℕ) :=
  ∀ x y : Point N, distance x y ≤ 256*scale n

theorem finish_length (h : Live B n D R F L) (hc : covers N n)
    (hd : Fintype.card ι ≤ 3) (hb : 32 ≤ B) (hs : L.Pairwise (distant n)) :
    L.length ≤ 1 := by
  match L with
  | [] | [_] => simp
  | P::Q::_ =>
    have ht := (List.pairwise_cons.mp hs).1 Q (by simp)
    obtain ⟨x,hx⟩ := ((h.good P (by simp)).history.account hd hb).nonempty
    obtain ⟨y,hy⟩ := ((h.good Q (by simp)).history.account hd hb).nonempty
    exact False.elim ((ht x hx y hy).not_ge (hc x y))

theorem process (hd : Fintype.card ι ≤ 3) (hb : 32 ≤ B) (hc : covers N (n+m))
    (hf : Frozen B n D R F) (h : Live B n D R F L) :
    Mixture (Final B (n+m) D R) (L ++ F.map Prod.snd) := by
  classical
  induction m generalizing n F L with
  | zero =>
    exact exhaust h (fun M hg hs => .leaf ⟨F,M,rfl,hf,hg,finish_length hg hc hd hb hs⟩)
  | succ m ih =>
    refine exhaust h ?_
    intro A hA hs
    let p (P : Packet N) := decide (¬ P.ready B n)
    let U := A.filter p
    let V := A.filter (fun P => !p P)
    have e : (U++V).Perm A := List.filter_append_perm p A
    have hu : ∀ P ∈ U, ¬ P.ready B n := by simp [U,p]
    have hv : ∀ P ∈ V, P.ready B n := by simp [V,p]
    obtain ⟨h₁,h₂⟩ := freeze hf (hA.perm e.symm)
      (e.symm.pairwise hs (fun h => Vortex.apart.symm h)) hu hv
    rw [show n+m.succ = n+1+m by omega] at hc ⊢
    have hg := ih hc h₁ h₂
    rw [save_map] at hg
    apply Mixture.perm (e.symm.append_right _)
    rw [List.append_assoc]
    exact Mixture.next hg

theorem decompose (hd : Fintype.card ι ≤ 3) (hb : 32 ≤ B) (hc : covers N n)
    (hg : ∀ P ∈ L, Good B 0 D R P)
    (hs : L.Pairwise (fun P Q => apart P.all Q.all 0)) :
    Mixture (Final B n D R) L := by
  have he : Frozen B 0 D R ([] : List (ℕ × Packet N)) :=
    ⟨by simp,by simp,by simp,.nil⟩
  have hl : Live B 0 D R [] L := ⟨hg,hs,by simp⟩
  simpa only [zero_add,List.map_nil,List.append_nil] using
    process (m:=n) hd hb (by simpa using hc) he hl

end Exciton.Boreas.Vortex
