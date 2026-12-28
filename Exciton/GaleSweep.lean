module

public import Exciton.GaleSparse
public import Exciton.CragSymmetry

/-! End a sweep on any larger set, retaining specified local degrees of freedom. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Glaze MeasureTheory Filter Topology Real
variable {A : ι → ℝ} {Λ D R α β γ ε : ℝ} {φ ψ f g : Wind N → ℝ}
    {p w : Wind N} {l₀ : List (Wind N)} {B : ℕ}

variable {I : Type} [Fintype I] {L : List (Packet N)}
    {v : I → Wind N} {b : I → ℝ}

variable [DecidableEq I] {T₀ : Type} [Fintype T₀] [Nonempty T₀] {V : I → T₀ → Wind N} {f₀ : I → T₀ → ℝ}
    {a : ι} {c : I → Point N} {d₀ : I → ℕ}
variable {π₀ : Point N → Point N} {Z₁ : Set (Point N × ℕ)}
    {k₀ : ℕ} {S T : Finset (Point N)} {b₀ : List (Wind N)}


theorem stop_route (h : Patch A T (l₀++b₀)) :
    Routes (Panel A S Z₁ l₀) b₀ (1/16) LinearMap.id 0 := by
  have hs := h.frame.suffix.safe (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num)
  refine ⟨⟨(panel_id A S Z₁ h.frame.prefix).1,hs.self,b₀,h.frame,?_,zero_add _⟩,hs⟩
  exact fun _ hp => patch_member h (List.mem_append.mpr (Or.inr hp)) _

omit [Nonempty T₀] in
theorem stop_sweep (h : Track A c d₀ V f₀ k₀ S Z₁ π₀ l₀) (hst : S ⊆ T)
    (hk : prior d₀ k₀ = univ) :
    ∃ m, Patch A T m ∧ Run (tests A N) (Endpoints N) LinearMap.id (cap m)
      (zone A S) m (Bath.total V) (Bath.total f₀) (toll k₀) := by
  obtain ⟨b,hb,_⟩ := h.2.2.1.grow hst
  have hf := h.2.2.2.finish hb.frame.suffix (fun _ hp => hb.frame.cross hp)
    (fun p hp => patch_member hb (List.mem_append.mpr (Or.inr hp)) _)
    (Ω'':=Endpoints N) ⟨rfl,rfl⟩ (fun _ _ he => by
      obtain ⟨rfl,rfl⟩ := he
      exact stop_route hb)
  have he : (cap b).comp (cap l₀) = cap (l₀++b) := LinearMap.ext hb.frame.cap_split
  rw [he,hk] at hf
  exact ⟨_,hb,hf.reindex (directions I T₀) (directions_sum V) (directions_sum f₀)⟩


omit [Nonempty T₀] in
theorem swept_line (h : Track A c d₀ V f₀ k₀ S Z₁ π₀ l₀) (hst : S ⊆ T)
    (hk : prior d₀ k₀ = univ) (hsym : Symmetric V f₀)
    (hφ : MildField φ α) (he : α ≤ 1/64) (he' : ∀ p, φ (-p) = φ p) :
    ∃ l φ' g' H', Patch A T l ∧ Jet φ' g' H' (1/16) ∧
      (∀ p ∈ zone A S, pool l (addFields (Bath.total V) (Bath.total f₀) (shell φ))
          p = shell φ' (cap l p)) ∧
      ∀ p ∈ zone A S, dot (cap l p) (g' 0) = 0 := by
  obtain ⟨l,hq,hr⟩ := stop_sweep h hst hk
  have hd : 2*α+toll k₀ ≤ 1/16 := by linarith only [he,toll_le k₀]
  obtain ⟨τ,h₁,h₂⟩ := hsym
  let e : Equiv.Perm (I → T₀) := Equiv.piCongrRight τ
  have h₃ (σ : I → T₀) : Bath.total V (e σ) = -Bath.total V σ := by
    rw [Bath.total,Bath.total,← sum_neg_distrib]
    exact sum_congr rfl fun i _ => h₁ i (σ i)
  have h₄ (σ : I → T₀) : Bath.total f₀ (e σ) = Bath.total f₀ σ :=
    sum_congr rfl fun i _ => h₂ i (σ i)
  obtain ⟨_,g',H',j,h₅,h₆⟩ := hr.even (hφ.start he A) hd he' e h₃ h₄
  exact ⟨l,_,g',H',hq,j.enlarge hd,fun p hp => h₅ p hp,fun p hp => h₆ p hp⟩


end Exciton.Boreas.Vortex
