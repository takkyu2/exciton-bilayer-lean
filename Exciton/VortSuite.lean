module

public import Exciton.VortSpace

/-! Every closed stopped family supplies simultaneously light, separated and symmetric shifts. -/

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


def shifts (A : ι → ℝ) (Λ : ℝ) (F : List (ℕ × Packet N)) (e : Row F → Edges N)
    (i : Row F) := signed (lift A Λ (e i) (packAt F i).val.2)

def fees (F : List (ℕ × Packet N)) (i : Row F) (t : Label) := -bias (packAt F i).fee t

omit [DecidableEq ι] [Fintype ι] [∀ i, NeZero (N i)] in
theorem symmetric_shifts (A : ι → ℝ) (Λ : ℝ) (F : List (ℕ × Packet N))
    (e : Row F → Edges N) : Symmetric (shifts A Λ F e) (fees F) :=
  ⟨fun _ => swapSign,fun _ _ => signed_swap ..,fun _ _ => congrArg Neg.neg (bias_swap ..)⟩

omit [Fintype ι] [∀ i, NeZero (N i)] in
theorem signed_zone {p : Wind N} (h : p ∈ zone A X) (t : Label) : signed p t ∈ zone A X := by
  rcases t with _|(_|_)
  · exact (zone A X).zero_mem
  · exact (zone A X).neg_mem h
  exact h

structure Suite (A : ι → ℝ) (Λ : ℝ) (a : ι) (F : List (ℕ × Packet N))
    (c : Row F → Point N) (e : Row F → Edges N) : Prop where
  inside : ∀ i, c i ∈ (packAt F i).sites
  integer : ∀ i, represents (packAt F i).val.1 (e i)
  waves : Waves A a c (genAt F) (shifts A Λ F e)

theorem Ready.suite (h : Ready B D R F L) (hd : 2 ≤ Fintype.card ι)
    (ha : Coeff A) (hc : Cold B D R Λ) (hw : regular N) (a : ι) :
    ∃ c e, Suite A Λ a F c e := by
  have hh (i : Row F) := F.get_mem i
  have hu (i : Row F) := (h.frozen.good _ (hh i)).choice hd ha hc
    (h.frozen.ready _ (hh i)) (h.closed _ (hh i)) hw (h.frozen.early _ (hh i))
  choose c e hi he ht using hu
  refine ⟨c,e,hi,he,ha,?_,?_,ht,?_⟩
  · intro i
    have hx := h.frozen.stage hc i
    have hs := hw.reserve hx.2 a
    unfold genAt
    have := outer_radius hx.1
    omega
  · intro i j hn hj
    exact h.frozen.clearance hc hn hj (hi i) (hi j)
  intro i j hj t
  refine signed_zone ((h.frozen.good _ (hh j)).zone_lift (he j).realizes ?_ A Λ) t
  exact fun _ hy => h.frozen.away hc hj (hi i) hy

end Exciton.Boreas.Vortex
