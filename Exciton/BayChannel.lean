module

public import Exciton.BayStep

/-! Three disjoint kinds of active contacts on the lattice of strong components. -/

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

abbrev Place (s r : ℕ) (N : Axis d → ℕ) := Plot d s r × Point N

abbrev Reach (d : Bool) := {p : Axis d × Bool × Bool // acrossFace p.2.1 p.2.2 p.1}
instance reachFinite (d : Bool) : Fintype (Reach d) := by classical exact Subtype.fintype _

abbrev SmallEdge (d : Bool) (s r : ℕ) := Σ i : Rack d s r, Short i

abbrev Channel (s r : ℕ) (N : Axis d → ℕ) :=
  Point N ⊕ (Point N × Reach d) ⊕ (Point N × SmallEdge d s r)

def source : Channel s r N → Place s r N
  | .inl o => (.inl false,o)
  | .inr (.inl (o,v)) => (.inl v.val.2.1,o)
  | .inr (.inr (o,z)) => (.inr (.inr (beginAt z.1 z.2).val),o)

def target : Channel s r N → Place s r N
  | .inl o => (.inl true,o)
  | .inr (.inl (o,v)) => (.inl v.val.2.2,tip (o,v.val.1))
  | .inr (.inr (o,z)) => (.inr (.inr (endAt z.1 z.2).val),o)

def mobile : Plot d s r → Prop
  | .inl _ => True
  | .inr (.inl _) => False
  | .inr (.inr _) => True

omit [NeZero s] [NeZero r] [∀ (i : Axis d), NeZero (N i)] in
theorem mobile_both (v : Channel s r N) :
    mobile (source v).1 ∧ mobile (target v).1 := by
  rcases v with o|⟨o,v⟩|⟨o,z⟩ <;> exact ⟨trivial,trivial⟩

omit [∀ (i : Axis d), NeZero (N i)] in
theorem moved (hN : ∀ i, 3 ≤ N i) (o : Point N) (i : Axis d) :
    tip (o,i) ≠ o := Torus.proper hN (fun _ => 1) (o,i)

omit [∀ (i : Axis d), NeZero (N i)] [NeZero s] [NeZero r] in
theorem distinct_channel (h : Wide s r) (hN : ∀ i, 3 ≤ N i) (v : Channel s r N) :
    source v ≠ target v := by
  rcases v with o|⟨o,v⟩|⟨o,i,z⟩
  · simp [source,target]
  · exact fun he => moved hN o v.val.1 (congrArg Prod.snd he.symm)
  intro he
  exact local_distinct h i z (Subtype.ext (Sum.inr.inj (Sum.inr.inj (congrArg Prod.fst he))))

end Atlas

end Exciton
