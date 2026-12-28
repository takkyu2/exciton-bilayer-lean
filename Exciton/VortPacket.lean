module

public import Exciton.VortHistory

/-! Marked integer input, current support and witnesses for one-sided eliminations. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


abbrev Raw (N : ι → ℕ) := Faces N × (Point N → ι → ℝ)

def mag (q : Faces N) : ℕ := ∑ x, ∑ i, ∑ j, (q x i j).natAbs ^ 2

structure Packet (N : ι → ℕ) where
  val : Raw N
  sites : Finset (Point N)
  gone : Finset (Point N)
  tags : ℕ
  mass : ℕ
  last : ℕ
  len : ℕ
  count : ℕ
  fee : ℝ

variable {B : ℕ} {D R : ℝ} {P Q S : Packet N}

def Packet.all (P : Packet N) := P.sites ∪ P.gone

def Packet.paid (P : Packet N) := P.count + P.gone.card

def Packet.ready (P : Packet N) (B n : ℕ) :=
  due B n P.last P.mass ∧ neutral P.val.1

def Packet.flip (P : Packet N) : Packet N := { P with val := -P.val }

def Packet.keep (P : Packet N) (y : Point N) : Packet N :=
  { P with gone := insert y P.gone, fee := P.fee + Real.log 4 }

def Packet.fuse (P Q : Packet N) (n : ℕ) : Packet N :=
  ⟨P.val + Q.val,P.sites ∪ Q.sites,P.gone ∪ Q.gone,P.tags + Q.tags,
    P.mass + Q.mass,n,P.len + Q.len + 512*scale n,P.count + Q.count + 1,
    P.fee + Q.fee + Real.log 4⟩

def Packet.next (P : Packet N) : Packet N :=
  { P with gone := ∅, count := P.paid }

structure Good (B n : ℕ) (D R : ℝ) (P : Packet N) : Prop where
  history : History B n P.sites P.val.1 P.mass P.last P.len P.count
  sparse : sparse P.gone (scale n)
  close : closeTo P.gone P.sites (scale n)
  cover : onSites P.val.1 P.sites
  marks : ∀ x ∉ P.sites, P.val.2 x = 0
  size : ∀ x i, |P.val.2 x i| ≤ R
  exact_mass : P.mass = mag P.val.1 + P.tags
  price : P.fee ≤ 100*P.mass - D*P.tags + 2*P.paid

def seed (x : Point N) (u : Raw N) (a : ℕ) (f : ℝ) : Packet N :=
  ⟨u,{x},∅,a,mag u.1+a,0,0,0,f⟩

theorem seed_good (B : ℕ) (x : Point N) (u : Raw N) (a : ℕ) (f : ℝ)
    (hu : ∀ y, y ≠ x → u.1 y = 0 ∧ u.2 y = 0)
    (hs : ∀ y i, |u.2 y i| ≤ R) (hm : 1 ≤ mag u.1+a)
    (hf : f ≤ 100*(↑(mag u.1+a:ℕ):ℝ) - D*a) :
    Good B 0 D R (seed x u a f) := by
  have hc : onSites u.1 {x} := fun y hy => (hu y (fun e => hy (mem_singleton.mpr e))).1
  exact ⟨.seed hc hm,by simp [seed,sparse],by simp [seed,closeTo],hc,
    fun y hy => (hu y (fun e => hy (mem_singleton.mpr e))).2,hs,rfl,
    by simpa only [seed,Packet.paid,card_empty,zero_add,Nat.cast_zero,mul_zero,add_zero]⟩

theorem mag_neg (q : Faces N) : mag (-q) = mag q := by
  simp [mag]

theorem Good.flip (h : Good B n D R P) : Good B n D R P.flip := by
  refine ⟨h.history.flip,h.sparse,h.close,h.cover.neg,?_,?_,?_,h.price⟩
  · intro x hx
    change -(P.val.2 x) = 0
    rw [h.marks x hx,neg_zero]
  · intro x i
    change |-(P.val.2 x i)| ≤ R
    rw [abs_neg]; exact h.size x i
  change P.mass = mag (-P.val.1) + P.tags
  rw [mag_neg,h.exact_mass]

theorem Good.next (h : Good B n D R P) (he : ¬ P.ready B n) :
    Good B (n+1) D R P.next := by
  refine ⟨h.history.wait h.sparse h.close (fun hd hn => he ⟨hd,hn⟩),
    by simp [Packet.next,Vortex.sparse],by simp [Packet.next,closeTo],h.cover,h.marks,h.size,h.exact_mass,?_⟩
  simpa only [Packet.next,Packet.paid,card_empty,add_zero] using h.price

end Exciton.Boreas.Vortex
