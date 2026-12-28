module

public import Exciton.VortCompare

/-! The integer representative and the controlled real one are in the same class modulo gradients. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

variable {a k : ι} {q : Faces N} {b b' : ι → Point N → ℝ} {w : ℕ}


theorem realizes.represents (h : realizes b q univ) (hc : Cycle q) (hn : neutral q)
    (hb : boxed o r q) (hd : 2 ≤ Fintype.card ι) (hr : r+1 ≤ s) (hf : fits N s)
    (he : ∀ k, boxed o s (b k)) : represents q b := by
  obtain ⟨u,hu,hb'⟩ := compact_integer hc hb (hf.mono (by omega)) hd hn
  obtain ⟨i,j,hij⟩ := axes hd
  have h₀ := h.closed_sub (cast_exact hu)
  obtain ⟨f,hf',_⟩ := h₀.compact hf (fun k => (he k).sub (((hb' k).mono hr).cast)) hij
  exact ⟨u,f,hu,by rw [hf',add_sub_cancel]⟩

theorem represents.realizes (h : represents q b) : realizes b q univ := by
  obtain ⟨u,f,hu,rfl⟩ := h
  intro x _ i j
  have he := cast_exact hu x (mem_univ _) i j
  have hd := congrFun (diff_comm i j f) x
  simp only [rcurl,fd,delta,diff,Pi.add_apply] at he hd ⊢
  linarith only [he,hd]

omit [Fintype ι] [∀ i, NeZero (N i)] in
theorem represents.neg (h : represents q b) : represents (-q) (-b) := by
  obtain ⟨u,f,hu,rfl⟩ := h
  refine ⟨-u,-f,?_,?_⟩
  · rw [← hu]; funext x i j
    simp only [curl,Pi.neg_apply]; abel
  funext i x
  simp only [castLines,Pi.neg_apply,Int.cast_neg,delta,diff,Pi.add_apply]
  abel

omit [Fintype ι] [∀ i, NeZero (N i)] in
theorem represents.add {p : Faces N} (h : represents q b) (h' : represents p b') :
    represents (q+p) (b+b') := by
  obtain ⟨u,f,hu,rfl⟩ := h
  obtain ⟨v,g,hv,rfl⟩ := h'
  refine ⟨u+v,f+g,by rw [curl_add,hu,hv],?_⟩
  rw [delta_add,show castLines (u+v) = castLines u+castLines v by funext i x; simp [castLines]]
  abel

end Exciton.Boreas.Vortex
