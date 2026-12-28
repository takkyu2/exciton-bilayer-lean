module

public import Exciton.TrayBalance

/-! There are exactly two hopping amplitudes; the mirror contacts match corresponding core vertices. -/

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

open Reservoir
variable {l' : Lone d s r} {ω : ℝ}

theorem tree_tag (h : Wide s r) (b : Bool) (x : Wood d s r) :
    who h (pack (treeAt h b x)) = .inl b := by
  rw [← owns_iff,unpack_pack]
  exact (tree_owned h b).mp ⟨x,rfl⟩

theorem tree_inside (h : Wide s r) (b : Bool) (x y : Wood d s r) (i : Axis d)
    (hi : road (treeAt h b x) (treeAt h b y) i.val) (w v : ℝ) :
    motifHop h w v (pack (treeAt h b x),i) = w := by
  obtain ⟨he,ht⟩ := (open_step i).mp hi
  exact ite_eq_left ⟨he,by rw [ht,tree_tag,tree_tag]⟩

omit [NeZero r] in
theorem mirror_road (h : Wide s r) (x y : Wood d s r) :
    road (treeAt h false x) (treeAt h true y) .y ↔
      x ∈ (motif d).core s r ∧ x = y := by
  constructor
  · intro he
    have hr := road_unit he
    have hc := (span_mirror (b:=false) (position_fits h x) (position_fits h y)).mp hr
    exact ⟨(plane_core h x).mp hc.1,sites_unique h hc.2⟩
  rintro ⟨hx,rfl⟩
  have hh := (plane_core h x).mpr hx
  intro i
  cases i <;> simp [level,treeAt,across,hh]

theorem mirror_weak (h : Wide s r) (hx : x ∈ (motif d).core s r) (w v : ℝ) :
    motifHop h w v (pack (treeAt h false x),yDir d) = v := by
  have ht := ((open_step (yDir d)).mp ((mirror_road h x x).mpr ⟨hx,rfl⟩)).2
  unfold motifHop
  apply ite_eq_right
  rintro ⟨_,he⟩
  simp only [ht,tree_tag] at he
  exact (show true ≠ false by decide) (Sum.inl.inj he)

theorem two (h : Wide s r) (d : Bool) {v : ℝ} (hv : 0 < v) (hw : v < w) :
    TwoValues (motifHop (d:=d) h w v) w v := by
  refine ⟨hv,hw,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨e,rfl⟩
    unfold motifHop
    split <;> simp
  intro u hu
  rcases (show u=w ∨ u=v from hu) with rfl|rfl
  · let z := root d s r
    let p := pin (s:=s) (r:=r) (xDir d,true) ⟨0,by have := middle s r; omega⟩
    have he : road (treeAt h false z) (treeAt h false p) (xDir d).val := by
      intro i
      cases i <;> norm_num [z,p,level,treeAt,across,zero,coord,spine,place,xDir]
    exact ⟨_,tree_inside h false z p _ he _ _⟩
  exact ⟨_,mirror_weak h ((plane_core h (root d s r)).mp rfl) _ _⟩

end Atlas

end Exciton
