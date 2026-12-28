module

public import Exciton.BayChannel

/-! The orientation chosen by the physical positive steps is unique, even on the short cycles. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas
set_option synthInstance.maxSize 512

open Grove Grove.Fan
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b u : Bool}

variable {a a' : Arm d} {k k' : Fin (len s r)} {j₀ j₁ : Fin (2*r)}
  {p q : Spot} {t v : ℤ} {x y : Wood d s r}

open Torus
variable {i₀ i₁ : Axis d}

variable {c c' : Full d s r} {a₀ a₁ : Cell d s r}

open Magnet Cold Embed Spread
variable {U w : ℝ} {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
  {e f : Duo d s r} {l : Lone d s r}

variable {m n : Twig d s r} {j₁' : Plot d s r}

variable {i₂ : Axis d}

open Fermi Virtual

variable {N : Axis d → ℕ} [∀ i, NeZero (N i)] {o o' o₀ o₁ : Point N}
    {l' : Lone d s r}

variable {v₀ v₁ : Channel s r N} {z₀ z₁ : SmallEdge d s r}
    {a₂ a₃ : Place s r N}

omit [NeZero s] [NeZero r] in
theorem short_edge (z : SmallEdge d s r) :
    tip (pack (beginAt z.1 z.2).val.val,z.2.val.2) = pack (endAt z.1 z.2).val.val :=
  z.2.property.choose_spec

omit [NeZero r] in
theorem short_unique (h : Wide s r) (hb : (beginAt z₀.1 z₀.2).val = (beginAt z₁.1 z₁.2).val)
    (he : (endAt z₀.1 z₀.2).val = (endAt z₁.1 z₁.2).val) : z₀ = z₁ := by
  apply (local_exact h).1
  apply Subtype.ext
  have hi := short_edge z₀
  rw [he,← short_edge z₁] at hi
  have hh := Winding.separate (fun i => le_trans (by decide) (side_len h i)) hi (by simp [hb])
  exact Prod.ext hb (Prod.mk.inj hh).2

omit [NeZero s] [NeZero r] in
theorem short_direct (h : Wide s r) (hb : (beginAt z₀.1 z₀.2).val = (endAt z₁.1 z₁.2).val)
    (he : (endAt z₀.1 z₀.2).val = (beginAt z₁.1 z₁.2).val) : False := by
  have hs (i : Axis d) : 3 ≤ side s r i := le_trans (by decide) (side_len h i)
  exact Winding.no_reverse hs (d:=(pack (beginAt z₀.1 z₀.2).val.val,z₀.2.val.2))
    (e:=(pack (beginAt z₁.1 z₁.2).val.val,z₁.2.val.2))
    (by rw [short_edge,hb]) (by rw [short_edge,he])

omit [∀ (i : Axis d), NeZero (N i)] [NeZero r] in
theorem channel_unique (h : Wide s r) (hN : ∀ i, 3 ≤ N i)
    (he : source v₀ = source v₁) (hf : target v₀ = target v₁) : v₀ = v₁ := by
  rcases v₀ with o|⟨o,⟨⟨i,b,u⟩,hi⟩⟩|⟨o,z⟩ <;>
    rcases v₁ with o'|⟨o',⟨⟨j,b',u'⟩,hj⟩⟩|⟨o',z'⟩ <;>
    simp only [source,target,Prod.mk.injEq,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,
      false_and,true_and] at he hf
  · rw [he]
  · exact (moved hN o' j (hf.2.symm.trans he.2)).elim
  · exact (moved hN o i (hf.2.trans he.2.symm)).elim
  · obtain ⟨rfl,rfl⟩ := he
    obtain ⟨rfl,hh⟩ := hf
    obtain rfl : i=j := congrArg Prod.snd (Winding.separate hN hh rfl)
    rfl
  obtain ⟨ha,rfl⟩ := he
  rw [short_unique h (z₀:=z) (z₁:=z') ha hf.1]

omit [∀ (i : Axis d), NeZero (N i)] [NeZero s] [NeZero r] in
theorem channel_direct (h : Wide s r) (hN : ∀ i, 3 ≤ N i)
    (he : source v₀ = target v₁) (hf : target v₀ = source v₁) : False := by
  rcases v₀ with o|⟨o,v⟩|⟨o,z⟩ <;> rcases v₁ with o'|⟨o',v'⟩|⟨o',z'⟩ <;>
    simp only [source,target,Prod.mk.injEq,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,
      false_and] at he hf
  · exact moved hN o' v'.val.1 (he.2.symm.trans hf.2)
  · exact moved hN o v.val.1 (hf.2.trans he.2.symm)
  · exact Winding.no_reverse hN (d:=(o,v.val.1)) (e:=(o',v'.val.1)) he.2 hf.2
  exact short_direct h (z₀:=z) (z₁:=z') he.1 hf.1

end Atlas

end Exciton
