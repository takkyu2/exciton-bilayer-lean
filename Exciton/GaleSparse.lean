module

public import Exciton.GaleStride
public import Exciton.TrailBudget

/-! Uniformly few sites are swept before all packet labels have been summed. -/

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

variable {F : List (ℕ × Packet N)} {L : List (Packet N)}
    {a : ι} {c : Row F → Point N} {e : Row F → Edges N} {J : Type} [Fintype J]

variable {Z₁ : Set (Point N × ℕ)}

theorem Ready.sparse (h : Ready B D R F L) (hc : Cold B D R Λ) (hw : regular N)
    (hs : Suite A Λ a F c e) (ht : Seen c (genAt F) n X Z₁) :
    (X.card:ℝ) ≤ (Fintype.card (Point N):ℝ)/5000 := by
  classical
  let U (k : ℕ) := univ.filter (fun x : Point N =>
    ∃ i, genAt F i = k ∧ distance (c i) x ≤ rad (clock k))
  have hb (k : ℕ) : (U k).card * (10000*2^k) ≤ Fintype.card (Point N) := by
    rcases (U k).eq_empty_or_nonempty with he|⟨x,hx⟩
    · simp [he]
    obtain ⟨i,hi,_⟩ := (mem_filter.mp hx).2
    have hu := h.frozen.stage hc i
    have hv : gap (clock k) ≤ N a := by
      rw [← hi]
      exact (gap_scale hu.1).trans (by have := hw.reserve hu.2 a; omega)
    apply stride_card hv
    intro y hy z hz
    obtain ⟨j,hj,hj'⟩ := (mem_filter.mp hy).2
    obtain ⟨l,hl,hl'⟩ := (mem_filter.mp hz).2
    by_cases hne : l = j
    · subst l
      have := tri z (c j) y
      rw [rev z (c j)] at this
      exact Or.inl (by omega)
    have hh := hs.waves.apart l j hne (by omega)
    rw [hl] at hh
    have := tri (c l) z (c j)
    have hy' := tri z y (c j)
    rw [rev y] at hy'
    exact Or.inr (by omega)
  have hu : X ⊆ (range (n+1)).biUnion U := by
    intro x hx
    obtain ⟨i,hi,hd⟩ := ht.cover x hx
    exact mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_lt hi),mem_filter.mpr
      ⟨mem_univ _,i,rfl,hd⟩⟩
  let M : ℝ := Fintype.card (Point N)
  calc
    _ ≤ ((∑ k ∈ range (n+1), (U k).card:ℕ) : ℝ) := by
      exact_mod_cast (card_le_card hu).trans card_biUnion_le
    _ ≤ ∑ k ∈ range (n+1), M/10000*(1/2:ℝ)^k := by
      rw [Nat.cast_sum]
      apply sum_le_sum
      intro k _
      rw [div_pow,one_pow,← mul_div_assoc, mul_one]
      have hh : ((U k).card:ℝ) * (10000*2^k) ≤ M := by unfold M; exact_mod_cast hb k
      apply (le_div_iff₀ (by positivity)).mpr
      apply (le_div_iff₀ (by norm_num)).mpr
      nlinarith only [hh]
    _ ≤ _ := by
      rw [← mul_sum]
      have hh := mul_le_mul_of_nonneg_left (Trails.half_le n)
        (by unfold M; positivity : 0 ≤ M/10000)
      change _ ≤ M / 5000
      linarith

end Exciton.Boreas.Vortex
