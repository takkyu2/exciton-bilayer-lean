module

public import Exciton.VortKeep

/-! Both active supports survive a genuine merge. All previous elimination witnesses are distinct. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


variable {B : ℕ} {D R : ℝ} {P Q S : Packet N}

theorem mag_join {p q : Faces N} (hp : onSites p X) (hq : onSites q Y) (h : Disjoint X Y) :
    mag (p+q) = mag p + mag q := by
  rw [mag,mag,mag,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hx : x ∈ X
  · simp [hq x (fun hy => disjoint_left.mp h hx hy)]
  simp [hp x hx]

theorem Good.fuse (h : Good B n D R P) (g : Good B n D R Q)
    (hd : apart P.all Q.all (3*(scale n-1))) (he : meet P.sites Q.sites (256*scale n)) :
    Good B n D R (P.fuse Q n) := by
  have hs : apart P.sites Q.sites (3*(scale n-1)) := hd.sub subset_union_left subset_union_left
  have hz : apart P.gone Q.gone (3*(scale n-1)) := hd.sub subset_union_right subset_union_right
  refine ⟨h.history.fuse g.history hs he,h.sparse.glue g.sparse hz,?_,
    h.cover.add g.cover,?_,?_,?_,?_⟩
  · intro z hz'
    rcases mem_union.mp hz' with hh|hh
    · obtain ⟨x,hx,he'⟩ := h.close z hh
      exact ⟨x,mem_union_left _ hx,he'⟩
    obtain ⟨x,hx,he'⟩ := g.close z hh
    exact ⟨x,mem_union_right _ hx,he'⟩
  · intro x hx
    change x ∉ P.sites ∪ Q.sites at hx
    rw [mem_union,not_or] at hx
    change P.val.2 x + Q.val.2 x = 0
    rw [h.marks x hx.1,g.marks x hx.2,zero_add]
  · intro x i
    change |P.val.2 x i + Q.val.2 x i| ≤ R
    by_cases hx : x ∈ P.sites
    · rw [g.marks x (fun hy => disjoint_left.mp hs.disjoint hx hy),Pi.zero_apply,add_zero]
      exact h.size x i
    rw [h.marks x hx,Pi.zero_apply,zero_add]
    exact g.size x i
  · change P.mass+Q.mass = mag (P.val.1+Q.val.1)+(P.tags+Q.tags)
    rw [mag_join h.cover g.cover hs.disjoint,h.exact_mass,g.exact_mass]
    omega
  have ha := h.price
  have hb := g.price
  simp only [Packet.fuse,Packet.paid,card_union_of_disjoint hz.disjoint,
    Nat.cast_add,Nat.cast_one] at ha hb ⊢
  linarith only [ha,hb,log_four]

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem Packet.fuse_all (P Q : Packet N) (n : ℕ) :
    (P.fuse Q n).all = P.all ∪ Q.all := by
  simp only [Packet.all,Packet.fuse]
  ext x
  simp only [mem_union]
  tauto

end Exciton.Boreas.Vortex
