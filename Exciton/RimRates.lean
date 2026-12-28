module

public import Exciton.RimChannels

/-! The actual contact matrices in the directed physical layout give the same local angular program and bounds. -/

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

open Filter Topology
variable {b₀ b₁ δ C ε : ℝ}

open Fermi Virtual Coupled

theorem connected (h : Wide s r) (hu : 0 < U) (hw : 0 < w) (d b : Bool) :
    Connected (oriented h d b w) U :=
  (forest h hu hw d b).positive

def physical (h : Wide s r) (hu : 0 < U) (hw : 0 < w) (d : Bool) (a F : ℝ) :=
  let L := large d s r
  let C := mirror h d
  let e := labels (count_width (Arm d) s r)
  driven (count (Arm d) r)
    ((law (connected h hu hw d false) (connected h hu hw d true) L L C 1).submatrix e e) a U F

theorem reroute (h : Wide s r) (hu : 0 < U) (hw : 0 < w) (d : Bool) (a F : ℝ) :
    physical h hu hw d a F = (motif d).program s r hw hu a F := by
  have he := direct_law (arrows h false) (arrows h true)
    ((rods d s r).connected hw hu) ((rods d s r).connected hw hu)
    (large d s r) (large d s r) (mirror h d) 1
  unfold physical
  dsimp only
  rw [show law (connected h hu hw d false) (connected h hu hw d true)
    (large d s r) (large d s r) (mirror h d) 1 = _ from he,mirror_eq]
  rfl

def actualJ (h : Wide s r) (hu : 0 < U) (hw : 0 < w) (b u : Bool) (i : Axis d) :=
  (Virtual.bond (connected h hu hw d b) (connected h hu hw d u)
    (wins d s r) (wins d s r) (links h b u i)).re

theorem J_eq (h : Wide s r) (hu : 0 < U) (hw : 0 < w) (b u : Bool) (i : Axis d) :
    actualJ h hu hw b u i = (motif d).rateAt s r hw hu (links h b u i) :=
  congrArg Complex.re (direct_bond (arrows h b) (arrows h u)
    ((rods d s r).connected hw hu) ((rods d s r).connected hw hu)
    (wins d s r) (wins d s r) (links h b u i))

theorem J_bounds {a F : ℝ} {i : Axis d} (h : Wide s r) (hu : 0 < U) (hw : 0 < w)
    (hf : (motif d).Coefficients s r hw hu a F) (he : acrossFace b u i) :
    let κ := (motif d).transverse s r hw hu a F
    a/(1024*s) ≤ coupling a U (actualJ h hu hw b u i) κ ∧
      coupling a U (actualJ h hu hw b u i) κ ≤ 1024*a/s := by
  rw [J_eq]
  exact hf.2 (i,true) (i,false) _ (visible h he)

theorem site_bounds {a F : ℝ} (h : Wide s r) (hu : 0 < U) (hw : 0 < w)
    (hf : (motif d).Coefficients s r hw hu a F) (b : Bool) (hx : x ∈ large d s r) :
    let κ := (motif d).transverse s r hw hu a F
    let z := (port (connected h hu hw d b) (wins d s r) x).re/κ
    1/(40*s) ≤ z ∧ z ≤ 12/(5*s) := by
  have he := direct_port (arrows h b) ((rods d s r).connected hw hu) (wins d s r) x
  rw [show port (connected h hu hw d b) (wins d s r) x = _ from he]
  exact hf.1 x hx

end Atlas

end Exciton
