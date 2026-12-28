module

public import Exciton.VortCleave

/-! Dimension three admits an integer primitive near the sites, independent of their diameter. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


variable {M : Type} [AddCommGroup M] {f g : Point N → M}
    {a : ι} {c : ZMod (N i)} {q : Faces N} {u : Lines N}


structure Localized (X : Finset (Point N)) (q : Faces N) (m : ℕ) (u : Lines N) : Prop where
  exact_curl : curl u = q
  holds : ∀ k x, x ∉ collar X (6*m+4) → u k x = 0
  bound : ∀ k x, |u k x| ≤ (mag q : ℤ)

theorem Localized.add {v : Lines N} {p : Faces N}
    (hu : Localized Y p m u) (hv : Localized Z q m v)
    (hp : onSites p Y) (hq : onSites q Z) (hd : Disjoint Y Z) :
    Localized (Y ∪ Z) (p+q) m (u+v) := by
  refine ⟨by rw [curl_add,hu.exact_curl,hv.exact_curl],?_,?_⟩
  · intro k x hx
    rw [collar_union,mem_union,not_or] at hx
    simp only [Pi.add_apply,hu.holds k x hx.1,hv.holds k x hx.2,add_zero]
  intro k x
  rw [mag_join hp hq hd,Nat.cast_add,Pi.add_apply,Pi.add_apply]
  exact (abs_add_le _ _).trans (add_le_add (hu.bound _ _) (hv.bound _ _))

theorem localized_ball (hd : Fintype.card ι = 3) (hf : fits N (2*m)) (ho : o ∈ X)
    (hs : onSites q X) (hc : Cycle q) (hx : X ⊆ ball o (2*m)) :
    ∃ u, Localized X q m u := by
  obtain ⟨i,j,he⟩ := axes (ι:=ι) (by omega)
  have hb := (hs.mono hx).boxed
  refine ⟨primitive o (2*m) q i j,primitive_curl hc hb hf he
    (small_plane hc hb hf hd.ge he),?_,primitive_bound _ _ _ he⟩
  intro k x hn
  refine (hb.primitive he k).ball hd.le ?_
  by_contra! he'
  exact hn (collar_iff.mpr ⟨o,ho,by omega⟩)

theorem three_local (hd : Fintype.card ι = 3) (hf : fits N (2*m)) (hm : X.card ≤ m)
    (hs : onSites q X) (hc : Cycle q) : ∃ u, Localized X q m u := by
  induction X using Finset.strongInductionOn generalizing q with
  | _ X ih =>
    by_cases he : X.Nonempty
    · obtain ⟨o,ho⟩ := he
      by_cases hx : X ⊆ ball o (2*X.card)
      · exact localized_ball hd hf ho hs hc (hx.trans (ball_inc _ (by omega)))
      obtain ⟨Y,Z,hy,hz,hu,ha⟩ := cleave ho hx
      rw [← hu] at hs ⊢
      obtain ⟨p,v,rfl,hp,hv⟩ := split_sites hs ha.disjoint
      obtain ⟨u,h₁⟩ := ih Y hy ((card_le_card hy.1).trans hm) hp (hc.left hp hv ha)
      rw [add_comm p v] at hc
      obtain ⟨w,h₂⟩ := ih Z hz ((card_le_card hz.1).trans hm) hv (hc.left hv hp ha.symm)
      exact ⟨_,h₁.add h₂ hp hv ha.disjoint⟩
    have hz : q = 0 := funext fun x => hs x (fun h => he ⟨x,h⟩)
    refine ⟨0,?_,fun _ _ _ => rfl,fun _ _ => by simp⟩
    rw [hz]
    ext; simp [curl]

end Exciton.Boreas.Vortex
